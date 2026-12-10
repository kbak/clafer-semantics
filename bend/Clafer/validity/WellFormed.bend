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
import ../../DPGraph/navigation/FiniteOrder.bend as Order
import ../../FormalCD/structure/Name.bend as Name

# SoSyM sections 5.3.4–5, 5.4–5 and 6.2.2; exact selected contract in
# Clafer.Syntax.AST.WellFormed. Indexed quantifiers cover every actual entry.
# Rank is a witness, names are semantic text, and reference cycles are allowed.
# [impl->req~clafer-input-wellformedness~1]
type WellFormed<-ast: Traversal.AST> is Type:
  WellFormed{
    unique_ids: Lists.Nodup(Context.DeclId,Occurrence.ids(Traversal.ast_entries(ast))),
    root_exists: Occurrence.Known(ast,Traversal.ast_root(ast)),
    root_origin: @+i: Occurrence.At(ast) ->
      ({Syntax.origin(Occurrence.declaration(ast,i)) == Syntax.SyntheticRoot{} : Syntax.Origin} -> {Occurrence.id(ast,i) == Traversal.ast_root(ast) : Context.DeclId}) &
      ({Occurrence.id(ast,i) == Traversal.ast_root(ast) : Context.DeclId} -> {Syntax.origin(Occurrence.declaration(ast,i)) == Syntax.SyntheticRoot{} : Syntax.Origin}),
    root_shape: @+i: Occurrence.At(ast) -> {Occurrence.id(ast,i) == Traversal.ast_root(ast) : Context.DeclId} ->
      {Occurrence.parent(ast,i) == None{} : Maybe<&2,Context.DeclId>} &
      ({Syntax.reference(Occurrence.declaration(ast,i)) == Syntax.BasicReference{} : Syntax.Reference} &
       ({Syntax.super(Occurrence.declaration(ast,i)) == None{} : Maybe<&2,Context.DeclId>} &
        {Syntax.abstract(Occurrence.declaration(ast,i)) == False{} : Bool})),
    parent_exists: @+i: Occurrence.At(ast) -> @+p: Context.DeclId ->
      {Occurrence.parent(ast,i) == Some{p} : Maybe<&2,Context.DeclId>} -> Occurrence.Known(ast,p),
    +parent_depth: Facts.ParentFacts(ast),
    parentless_abstract: @+i: Occurrence.At(ast) -> {Occurrence.parent(ast,i) == None{} : Maybe<&2,Context.DeclId>} ->
      ({Occurrence.id(ast,i) == Traversal.ast_root(ast) : Context.DeclId} -> Empty) ->
      {Syntax.abstract(Occurrence.declaration(ast,i)) == True{} : Bool},
    nested_abstract: @+d: Occurrence.At(ast) -> @+p: Occurrence.At(ast) -> Occurrence.Parent(ast,p,d) ->
      {Syntax.abstract(Occurrence.declaration(ast,d)) == True{} : Bool} ->
      {Syntax.abstract(Occurrence.declaration(ast,p)) == True{} : Bool},
    primitive_shape: @+i: Occurrence.At(ast) -> @+domain: Syntax.PrimitiveDomain ->
      {Syntax.origin(Occurrence.declaration(ast,i)) == Syntax.Primitive{domain} : Syntax.Origin} ->
      {Occurrence.parent(ast,i) == Some{Traversal.ast_root(ast)} : Maybe<&2,Context.DeclId>} &
      ({Syntax.reference(Occurrence.declaration(ast,i)) == Syntax.BasicReference{} : Syntax.Reference} &
       ({Syntax.super(Occurrence.declaration(ast,i)) == None{} : Maybe<&2,Context.DeclId>} &
        Name.Same(Syntax.name(Occurrence.declaration(ast,i)),Syntax.primitive_name(domain)))),
    unique_domains: @+i: Occurrence.At(ast) -> @+j: Occurrence.At(ast) -> @+domain: Syntax.PrimitiveDomain ->
      {Syntax.origin(Occurrence.declaration(ast,i)) == Syntax.Primitive{domain} : Syntax.Origin} ->
      {Syntax.origin(Occurrence.declaration(ast,j)) == Syntax.Primitive{domain} : Syntax.Origin} ->
      {Occurrence.entry(ast,i) == Occurrence.entry(ast,j) : Traversal.Located},
    targets_resolved: @+i: Occurrence.At(ast) -> @+t: Context.DeclId ->
      {Syntax.target(Syntax.reference(Occurrence.declaration(ast,i))) == Some{t} : Maybe<&2,Context.DeclId>} -> Occurrence.Known(ast,t),
    supers_resolved: @+i: Occurrence.At(ast) -> @+s: Context.DeclId ->
      {Syntax.super(Occurrence.declaration(ast,i)) == Some{s} : Maybe<&2,Context.DeclId>} -> Occurrence.Known(ast,s),
    inheritance_kind: @+d: Occurrence.At(ast) -> @+s: Occurrence.At(ast) -> Occurrence.Super(ast,s,d) ->
      Kinds.CanExtend(Syntax.kind(Syntax.reference(Occurrence.declaration(ast,d))),Syntax.kind(Syntax.reference(Occurrence.declaration(ast,s)))),
    inheritance_parent: @+d: Occurrence.At(ast) -> @+s: Occurrence.At(ast) -> Occurrence.Super(ast,s,d) ->
      ({Occurrence.parent(ast,s) == None{} : Maybe<&2,Context.DeclId>} -> Empty) ->
      {Occurrence.parent(ast,d) == Occurrence.parent(ast,s) : Maybe<&2,Context.DeclId>},
    +inheritance_rank: Facts.Ranked<ast>,
    valid_bounds: @+i: Occurrence.At(ast) ->
      Defaults.ValidRange(Syntax.effective_multiplicity(Syntax.multiplicity(Occurrence.declaration(ast,i)))) &
      Defaults.ValidRange(Defaults.group_range(Syntax.effective_group(Syntax.group(Occurrence.declaration(ast,i))))),
    defaults: @+i: Occurrence.At(ast) -> {Syntax.origin(Occurrence.declaration(ast,i)) == Syntax.User{} : Syntax.Origin} ->
      @+p: Maybe<&2,Occurrence.At(ast)> -> @+s: Maybe<&2,Occurrence.At(ast)> ->
      {Occurrence.option_id(ast,p) == Occurrence.parent(ast,i) : Maybe<&2,Context.DeclId>} ->
      {Occurrence.option_id(ast,s) == Syntax.super(Occurrence.declaration(ast,i)) : Maybe<&2,Context.DeclId>} ->
      Defaults.Defaults(Occurrence.declaration(ast,i),Occurrence.option_decl(ast,p),Occurrence.option_decl(ast,s)),
    constraints_resolved: @+i: Occurrence.At(ast) -> @+j: Occurrence.Constraints(ast,i) ->
      {Context.constraint_context(Occurrence.constraint(ast,i,j)) == Occurrence.id(ast,i) : Context.DeclId} &
      Resolution.Resolved(value => Occurrence.Known(ast,value),Occurrence.constraint(ast,i,j))
  }
