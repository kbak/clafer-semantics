import Base
import ./Support.bend as Support
import ../syntax/Context.bend as Context
import ../syntax/Lists.bend as Lists
import ../syntax/Resolution.bend as SyntaxResolution

# Every recorded boundary occurrence and binder-domain occurrence maps to its
# own support vertex while preserving repeated resolved IDs.
type VertexFor<+s: Support.Support, -id: Context.DeclId> is Data:
  VertexFor{
    +vertex: Support.Vertex(s),
    +id_eq: {Support.class_id(s,vertex) == id : Context.DeclId}
  }

def vertex_of(+s: Support.Support, -id: Context.DeclId, vf: VertexFor<s,id>) -> Support.Vertex(s):
  match vf:
    case VertexFor{v,eq}: v

def vertex_id_eq(+s: Support.Support, -id: Context.DeclId, +vf: VertexFor<s,id>) ->
    {Support.class_id(s,vertex_of(s,id,vf)) == id : Context.DeclId}:
  match vf:
    case VertexFor{v,eq}: eq

# [impl->req~clafer-core-binding~1]
type Boundary<+s: Support.Support, +c: Context.Constraint> is Data:
  Boundary{
    +context_eq: {Support.class_id(s,Support.context(s)) == Context.constraint_context(c) : Context.DeclId},
    +occurrences: Support.AllD(Context.DeclId,id => VertexFor<s,id>,Context.constraint_scope(c)),
    +domains: Support.AllD(Context.Binder,
      b => Support.AllD(Context.DeclId,id => VertexFor<s,id>,Context.binder_domain(b)),
      Context.constraint_binders(c))
  }

def context_eq(+s: Support.Support, +c: Context.Constraint, +b: Boundary<s,c>) ->
    {Support.class_id(s,Support.context(s)) == Context.constraint_context(c) : Context.DeclId}:
  match b:
    case Boundary{ctx,occs,doms}: ctx

def occurrence_entry(+s: Support.Support, +c: Context.Constraint, +b: Boundary<s,c>,
    +i: SyntaxResolution.Occurrence(c)) -> VertexFor<s,SyntaxResolution.referenced(c,i)>:
  match b:
    case Boundary{ctx,occs,doms}:
      Support.all_d_at(Context.DeclId,Context.constraint_scope(c),id => VertexFor<s,id>,i,occs)

def occurrence(+s: Support.Support, +c: Context.Constraint, +b: Boundary<s,c>,
    +i: SyntaxResolution.Occurrence(c)) -> Support.Vertex(s):
  vertex_of(s,SyntaxResolution.referenced(c,i),occurrence_entry(s,c,b,i))

# [proof->req~clafer-core-binding~1]
def occurrence_eq(+s: Support.Support, +c: Context.Constraint, +b: Boundary<s,c>,
    +i: SyntaxResolution.Occurrence(c)) ->
    {Support.class_id(s,occurrence(s,c,b,i)) == SyntaxResolution.referenced(c,i) : Context.DeclId}:
  vertex_id_eq(s,SyntaxResolution.referenced(c,i),occurrence_entry(s,c,b,i))

def domain_entry(+s: Support.Support, +c: Context.Constraint, +b: Boundary<s,c>,
    +bi: Lists.At(Context.Binder,Context.constraint_binders(c)),
    +di: Lists.At(Context.DeclId,Context.binder_domain(SyntaxResolution.binder_at(c,bi)))) ->
    VertexFor<s,Lists.get(Context.DeclId,Context.binder_domain(SyntaxResolution.binder_at(c,bi)),di)>:
  match b:
    case Boundary{ctx,occs,doms}:
      Support.all_d_at(Context.DeclId,Context.binder_domain(SyntaxResolution.binder_at(c,bi)),id => VertexFor<s,id>,di,
        Support.all_d_at(Context.Binder,Context.constraint_binders(c),
          bnd => Support.AllD(Context.DeclId,id => VertexFor<s,id>,Context.binder_domain(bnd)),bi,doms))

def domain(+s: Support.Support, +c: Context.Constraint, +b: Boundary<s,c>,
    +bi: Lists.At(Context.Binder,Context.constraint_binders(c)),
    +di: Lists.At(Context.DeclId,Context.binder_domain(SyntaxResolution.binder_at(c,bi)))) ->
    Support.Vertex(s):
  vertex_of(s,Lists.get(Context.DeclId,Context.binder_domain(SyntaxResolution.binder_at(c,bi)),di),domain_entry(s,c,b,bi,di))

# [proof->req~clafer-core-binding~1]
def domain_eq(+s: Support.Support, +c: Context.Constraint, +b: Boundary<s,c>,
    +bi: Lists.At(Context.Binder,Context.constraint_binders(c)),
    +di: Lists.At(Context.DeclId,Context.binder_domain(SyntaxResolution.binder_at(c,bi)))) ->
    {Support.class_id(s,domain(s,c,b,bi,di)) == Lists.get(Context.DeclId,Context.binder_domain(SyntaxResolution.binder_at(c,bi)),di) : Context.DeclId}:
  vertex_id_eq(s,Lists.get(Context.DeclId,Context.binder_domain(SyntaxResolution.binder_at(c,bi)),di),domain_entry(s,c,b,bi,di))
