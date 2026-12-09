import Base
import ../syntax/Context.bend as Context
import ../syntax/Data.bend as Syntax
import ../syntax/Defaults.bend as Defaults
import ../syntax/Kinds.bend as Kinds
import ../syntax/Lists.bend as Lists
import ../syntax/Resolution.bend as Resolution
import ../syntax/Traversal.bend as Traversal
import ./Occurrence.bend as Occurrence
import ./Rank.bend as Rank
import ./Facts.bend as Facts
import ./WellFormed.bend as Input
import ../../DPGraph/navigation/FiniteOrder.bend as Order
import ../../FormalCD/structure/Name.bend as Name


# Public projections preserve all original obligations. Each consumes one
# validity certificate; no affine record is implicitly duplicated.

def unique_ids(+ast: Traversal.AST,valid: Input.WellFormed<ast>) ->
    Lists.Nodup(Context.DeclId,Occurrence.ids(Traversal.ast_entries(ast))):
  match valid:
    case Input.WellFormed{unique_ids,root_exists,root_origin,root_shape,parent_exists,parent_depth,parentless_abstract,nested_abstract,primitive_shape,unique_domains,targets_resolved,supers_resolved,inheritance_kind,inheritance_parent,inheritance_rank,valid_bounds,defaults,constraints_resolved}: unique_ids

def root_exists(+ast: Traversal.AST,valid: Input.WellFormed<ast>) ->
    Occurrence.Known(ast,Traversal.ast_root(ast)):
  match valid:
    case Input.WellFormed{unique_ids,root_exists,root_origin,root_shape,parent_exists,parent_depth,parentless_abstract,nested_abstract,primitive_shape,unique_domains,targets_resolved,supers_resolved,inheritance_kind,inheritance_parent,inheritance_rank,valid_bounds,defaults,constraints_resolved}: root_exists

def root_origin(+ast: Traversal.AST,valid: Input.WellFormed<ast>) ->
    @+i: Occurrence.At(ast) ->
      ({Syntax.origin(Occurrence.declaration(ast,i)) == Syntax.SyntheticRoot{} : Syntax.Origin} -> {Occurrence.id(ast,i) == Traversal.ast_root(ast) : Context.DeclId}) &
      ({Occurrence.id(ast,i) == Traversal.ast_root(ast) : Context.DeclId} -> {Syntax.origin(Occurrence.declaration(ast,i)) == Syntax.SyntheticRoot{} : Syntax.Origin}):
  match valid:
    case Input.WellFormed{unique_ids,root_exists,root_origin,root_shape,parent_exists,parent_depth,parentless_abstract,nested_abstract,primitive_shape,unique_domains,targets_resolved,supers_resolved,inheritance_kind,inheritance_parent,inheritance_rank,valid_bounds,defaults,constraints_resolved}: root_origin

def root_shape(+ast: Traversal.AST,valid: Input.WellFormed<ast>) ->
    @+i: Occurrence.At(ast) -> {Occurrence.id(ast,i) == Traversal.ast_root(ast) : Context.DeclId} ->
      {Occurrence.parent(ast,i) == None{} : Maybe<&2,Context.DeclId>} &
      ({Syntax.reference(Occurrence.declaration(ast,i)) == Syntax.BasicReference{} : Syntax.Reference} &
       ({Syntax.super(Occurrence.declaration(ast,i)) == None{} : Maybe<&2,Context.DeclId>} &
        {Syntax.abstract(Occurrence.declaration(ast,i)) == False{} : Bool})):
  match valid:
    case Input.WellFormed{unique_ids,root_exists,root_origin,root_shape,parent_exists,parent_depth,parentless_abstract,nested_abstract,primitive_shape,unique_domains,targets_resolved,supers_resolved,inheritance_kind,inheritance_parent,inheritance_rank,valid_bounds,defaults,constraints_resolved}: root_shape

def parent_exists(+ast: Traversal.AST,valid: Input.WellFormed<ast>) ->
    @+i: Occurrence.At(ast) -> @+p: Context.DeclId ->
      {Occurrence.parent(ast,i) == Some{p} : Maybe<&2,Context.DeclId>} -> Occurrence.Known(ast,p):
  match valid:
    case Input.WellFormed{unique_ids,root_exists,root_origin,root_shape,parent_exists,parent_depth,parentless_abstract,nested_abstract,primitive_shape,unique_domains,targets_resolved,supers_resolved,inheritance_kind,inheritance_parent,inheritance_rank,valid_bounds,defaults,constraints_resolved}: parent_exists

def parent_depth(+ast: Traversal.AST,valid: Input.WellFormed<ast>) ->
    Facts.ParentFacts(ast):
  match valid:
    case Input.WellFormed{unique_ids,root_exists,root_origin,root_shape,parent_exists,parent_depth,parentless_abstract,nested_abstract,primitive_shape,unique_domains,targets_resolved,supers_resolved,inheritance_kind,inheritance_parent,inheritance_rank,valid_bounds,defaults,constraints_resolved}: parent_depth

def parentless_abstract(+ast: Traversal.AST,valid: Input.WellFormed<ast>) ->
    @+i: Occurrence.At(ast) -> {Occurrence.parent(ast,i) == None{} : Maybe<&2,Context.DeclId>} ->
      ({Occurrence.id(ast,i) == Traversal.ast_root(ast) : Context.DeclId} -> Empty) ->
      {Syntax.abstract(Occurrence.declaration(ast,i)) == True{} : Bool}:
  match valid:
    case Input.WellFormed{unique_ids,root_exists,root_origin,root_shape,parent_exists,parent_depth,parentless_abstract,nested_abstract,primitive_shape,unique_domains,targets_resolved,supers_resolved,inheritance_kind,inheritance_parent,inheritance_rank,valid_bounds,defaults,constraints_resolved}: parentless_abstract

def nested_abstract(+ast: Traversal.AST,valid: Input.WellFormed<ast>) ->
    @+d: Occurrence.At(ast) -> @+p: Occurrence.At(ast) -> Occurrence.Parent(ast,p,d) ->
      {Syntax.abstract(Occurrence.declaration(ast,d)) == True{} : Bool} ->
      {Syntax.abstract(Occurrence.declaration(ast,p)) == True{} : Bool}:
  match valid:
    case Input.WellFormed{unique_ids,root_exists,root_origin,root_shape,parent_exists,parent_depth,parentless_abstract,nested_abstract,primitive_shape,unique_domains,targets_resolved,supers_resolved,inheritance_kind,inheritance_parent,inheritance_rank,valid_bounds,defaults,constraints_resolved}: nested_abstract

def primitive_shape(+ast: Traversal.AST,valid: Input.WellFormed<ast>) ->
    @+i: Occurrence.At(ast) -> @+domain: Syntax.PrimitiveDomain ->
      {Syntax.origin(Occurrence.declaration(ast,i)) == Syntax.Primitive{domain} : Syntax.Origin} ->
      {Occurrence.parent(ast,i) == Some{Traversal.ast_root(ast)} : Maybe<&2,Context.DeclId>} &
      ({Syntax.reference(Occurrence.declaration(ast,i)) == Syntax.BasicReference{} : Syntax.Reference} &
       ({Syntax.super(Occurrence.declaration(ast,i)) == None{} : Maybe<&2,Context.DeclId>} &
        Name.Same(Syntax.name(Occurrence.declaration(ast,i)),Syntax.primitive_name(domain)))):
  match valid:
    case Input.WellFormed{unique_ids,root_exists,root_origin,root_shape,parent_exists,parent_depth,parentless_abstract,nested_abstract,primitive_shape,unique_domains,targets_resolved,supers_resolved,inheritance_kind,inheritance_parent,inheritance_rank,valid_bounds,defaults,constraints_resolved}: primitive_shape

def unique_domains(+ast: Traversal.AST,valid: Input.WellFormed<ast>) ->
    @+i: Occurrence.At(ast) -> @+j: Occurrence.At(ast) -> @+domain: Syntax.PrimitiveDomain ->
      {Syntax.origin(Occurrence.declaration(ast,i)) == Syntax.Primitive{domain} : Syntax.Origin} ->
      {Syntax.origin(Occurrence.declaration(ast,j)) == Syntax.Primitive{domain} : Syntax.Origin} ->
      {Occurrence.entry(ast,i) == Occurrence.entry(ast,j) : Traversal.Located}:
  match valid:
    case Input.WellFormed{unique_ids,root_exists,root_origin,root_shape,parent_exists,parent_depth,parentless_abstract,nested_abstract,primitive_shape,unique_domains,targets_resolved,supers_resolved,inheritance_kind,inheritance_parent,inheritance_rank,valid_bounds,defaults,constraints_resolved}: unique_domains

def targets_resolved(+ast: Traversal.AST,valid: Input.WellFormed<ast>) ->
    @+i: Occurrence.At(ast) -> @+t: Context.DeclId ->
      {Syntax.target(Syntax.reference(Occurrence.declaration(ast,i))) == Some{t} : Maybe<&2,Context.DeclId>} -> Occurrence.Known(ast,t):
  match valid:
    case Input.WellFormed{unique_ids,root_exists,root_origin,root_shape,parent_exists,parent_depth,parentless_abstract,nested_abstract,primitive_shape,unique_domains,targets_resolved,supers_resolved,inheritance_kind,inheritance_parent,inheritance_rank,valid_bounds,defaults,constraints_resolved}: targets_resolved

def supers_resolved(+ast: Traversal.AST,valid: Input.WellFormed<ast>) ->
    @+i: Occurrence.At(ast) -> @+s: Context.DeclId ->
      {Syntax.super(Occurrence.declaration(ast,i)) == Some{s} : Maybe<&2,Context.DeclId>} -> Occurrence.Known(ast,s):
  match valid:
    case Input.WellFormed{unique_ids,root_exists,root_origin,root_shape,parent_exists,parent_depth,parentless_abstract,nested_abstract,primitive_shape,unique_domains,targets_resolved,supers_resolved,inheritance_kind,inheritance_parent,inheritance_rank,valid_bounds,defaults,constraints_resolved}: supers_resolved

def inheritance_kind(+ast: Traversal.AST,valid: Input.WellFormed<ast>) ->
    @+d: Occurrence.At(ast) -> @+s: Occurrence.At(ast) -> Occurrence.Super(ast,s,d) ->
      Kinds.CanExtend(Syntax.kind(Syntax.reference(Occurrence.declaration(ast,d))),Syntax.kind(Syntax.reference(Occurrence.declaration(ast,s)))):
  match valid:
    case Input.WellFormed{unique_ids,root_exists,root_origin,root_shape,parent_exists,parent_depth,parentless_abstract,nested_abstract,primitive_shape,unique_domains,targets_resolved,supers_resolved,inheritance_kind,inheritance_parent,inheritance_rank,valid_bounds,defaults,constraints_resolved}: inheritance_kind

def inheritance_parent(+ast: Traversal.AST,valid: Input.WellFormed<ast>) ->
    @+d: Occurrence.At(ast) -> @+s: Occurrence.At(ast) -> Occurrence.Super(ast,s,d) ->
      ({Occurrence.parent(ast,s) == None{} : Maybe<&2,Context.DeclId>} -> Empty) ->
      {Occurrence.parent(ast,d) == Occurrence.parent(ast,s) : Maybe<&2,Context.DeclId>}:
  match valid:
    case Input.WellFormed{unique_ids,root_exists,root_origin,root_shape,parent_exists,parent_depth,parentless_abstract,nested_abstract,primitive_shape,unique_domains,targets_resolved,supers_resolved,inheritance_kind,inheritance_parent,inheritance_rank,valid_bounds,defaults,constraints_resolved}: inheritance_parent

def inheritance_rank(+ast: Traversal.AST,valid: Input.WellFormed<ast>) ->
    Facts.Ranked<ast>:
  match valid:
    case Input.WellFormed{unique_ids,root_exists,root_origin,root_shape,parent_exists,parent_depth,parentless_abstract,nested_abstract,primitive_shape,unique_domains,targets_resolved,supers_resolved,inheritance_kind,inheritance_parent,inheritance_rank,valid_bounds,defaults,constraints_resolved}: inheritance_rank

def valid_bounds(+ast: Traversal.AST,valid: Input.WellFormed<ast>) ->
    @+i: Occurrence.At(ast) ->
      Defaults.ValidRange(Syntax.effective_multiplicity(Syntax.multiplicity(Occurrence.declaration(ast,i)))) &
      Defaults.ValidRange(Defaults.group_range(Syntax.effective_group(Syntax.group(Occurrence.declaration(ast,i))))):
  match valid:
    case Input.WellFormed{unique_ids,root_exists,root_origin,root_shape,parent_exists,parent_depth,parentless_abstract,nested_abstract,primitive_shape,unique_domains,targets_resolved,supers_resolved,inheritance_kind,inheritance_parent,inheritance_rank,valid_bounds,defaults,constraints_resolved}: valid_bounds

def defaults(+ast: Traversal.AST,valid: Input.WellFormed<ast>) ->
    @+i: Occurrence.At(ast) -> {Syntax.origin(Occurrence.declaration(ast,i)) == Syntax.User{} : Syntax.Origin} ->
      @+p: Maybe<&2,Occurrence.At(ast)> -> @+s: Maybe<&2,Occurrence.At(ast)> ->
      {Occurrence.option_id(ast,p) == Occurrence.parent(ast,i) : Maybe<&2,Context.DeclId>} ->
      {Occurrence.option_id(ast,s) == Syntax.super(Occurrence.declaration(ast,i)) : Maybe<&2,Context.DeclId>} ->
      Defaults.Defaults(Occurrence.declaration(ast,i),Occurrence.option_decl(ast,p),Occurrence.option_decl(ast,s)):
  match valid:
    case Input.WellFormed{unique_ids,root_exists,root_origin,root_shape,parent_exists,parent_depth,parentless_abstract,nested_abstract,primitive_shape,unique_domains,targets_resolved,supers_resolved,inheritance_kind,inheritance_parent,inheritance_rank,valid_bounds,defaults,constraints_resolved}: defaults

def constraints_resolved(+ast: Traversal.AST,valid: Input.WellFormed<ast>) ->
    @+i: Occurrence.At(ast) -> @+j: Occurrence.Constraints(ast,i) ->
      {Context.constraint_context(Occurrence.constraint(ast,i,j)) == Occurrence.id(ast,i) : Context.DeclId} &
      Resolution.Resolved(value => Occurrence.Known(ast,value),Occurrence.constraint(ast,i,j)):
  match valid:
    case Input.WellFormed{unique_ids,root_exists,root_origin,root_shape,parent_exists,parent_depth,parentless_abstract,nested_abstract,primitive_shape,unique_domains,targets_resolved,supers_resolved,inheritance_kind,inheritance_parent,inheritance_rank,valid_bounds,defaults,constraints_resolved}: constraints_resolved
