import Base
import ../syntax/Context.bend as Context
import ../syntax/Data.bend as Syntax
import ../syntax/Traversal.bend as Traversal
import ./Occurrence.bend as Occurrence
import ./Rank.bend as Rank
import ./Facts.bend as Facts
import ./WellFormed.bend as Input
import ./Project.bend as Project
import ../../DPGraph/navigation/FiniteOrder.bend as Order

# SoSyM selected input conditions; these conclusions use the original depth
# and inheritance rank witnesses, not a search bound.
# [proof->req~clafer-input-wellformedness~1]
def parent_lower(+ast: Traversal.AST,valid: Input.WellFormed<ast>,+d: Occurrence.At(ast),+p: Occurrence.At(ast),edge: Occurrence.Parent(ast,p,d)) ->
    Order.LE(1n+Occurrence.depth(ast,p),Occurrence.depth(ast,d)):
  Facts.parent_lower(ast,d,p,Project.parent_depth(ast,valid),edge)

# [proof->req~clafer-input-wellformedness~1]
def no_self_parent(+ast: Traversal.AST,valid: Input.WellFormed<ast>,+i: Occurrence.At(ast)) -> Occurrence.Parent(ast,i,i) -> Empty:
  self => Rank.strict_irrefl(Occurrence.depth(ast,i),parent_lower(ast,valid,i,i,self))

def no_self_ranked(+ast: Traversal.AST,+ranked: Facts.Ranked<ast>,+i: Occurrence.At(ast)) -> Occurrence.Super(ast,i,i) -> Empty:
  self => Rank.strict_irrefl(Rank.value(Facts.ranks(ast,ranked),Occurrence.id(ast,i)),
    Facts.super_lower(ast,Facts.ranks(ast,ranked),i,i,Facts.ranking(ast,ranked),self))

# [proof->req~clafer-input-wellformedness~1]
def no_self_super(+ast: Traversal.AST,valid: Input.WellFormed<ast>,+i: Occurrence.At(ast)) -> Occurrence.Super(ast,i,i) -> Empty:
  no_self_ranked(ast,Project.inheritance_rank(ast,valid),i)

# A selected primitive keeps its original resolved ID and need not be one of
# three mandatory declarations; only present primitive declarations are checked.
# Actual occurrence constraints similarly expose full resolution evidence via
# Project.constraints_resolved, with repeated scope/domain positions retained.

def lower_target(-first: Nat,-second: Nat,-larger: Nat,equal: {first == second : Nat},proof: Order.LE(1n+first,larger)) -> Order.LE(1n+second,larger):
  %equal : Order.LE(1n+_,larger)
  proof

def rank_at_known(+ast: Traversal.AST,+ranked: Facts.Ranked<ast>,+i: Occurrence.At(ast),+s: Context.DeclId,
    +edge: {Syntax.super(Occurrence.declaration(ast,i)) == Some{s} : Maybe<&2,Context.DeclId>},
    known: Occurrence.Known(ast,s)) -> Order.LE(1n+Rank.value(Facts.ranks(ast,ranked),s),Rank.value(Facts.ranks(ast,ranked),Occurrence.id(ast,i))):
  match known:
    case (j,same):
      +j: Occurrence.At(ast) = j
      +same: {Occurrence.id(ast,j) == s : Context.DeclId} = same
      lower_target(Rank.value(Facts.ranks(ast,ranked),Occurrence.id(ast,j)),Rank.value(Facts.ranks(ast,ranked),s),Rank.value(Facts.ranks(ast,ranked),Occurrence.id(ast,i)),
        Equal.cong(Context.DeclId,Nat,x => Rank.value(Facts.ranks(ast,ranked),x),Occurrence.id(ast,j),s,same),
        Facts.super_lower(ast,Facts.ranks(ast,ranked),i,j,Facts.ranking(ast,ranked),
          Equal.trans(Maybe<&2,Context.DeclId>,Syntax.super(Occurrence.declaration(ast,i)),Some{s},Some{Occurrence.id(ast,j)},edge,
            Equal.cong(Context.DeclId,Maybe<&2,Context.DeclId>,x => Some{x},s,Occurrence.id(ast,j),Equal.sym(Context.DeclId,Occurrence.id(ast,j),s,same)))))

# Resolved supers extend the finite occurrence facts to the original rank law
# quantified over every resolved identifier supplied at a super position.
# [proof->req~clafer-input-wellformedness~1]
def rank_decreasing(+ast: Traversal.AST,+ranked: Facts.Ranked<ast>,
    resolved: @+i: Occurrence.At(ast) -> @+s: Context.DeclId ->
      {Syntax.super(Occurrence.declaration(ast,i)) == Some{s} : Maybe<&2,Context.DeclId>} -> Occurrence.Known(ast,s)) ->
    Rank.Decreasing(ast,Facts.ranks(ast,ranked)):
  i => s => edge =>
    +edge: {Syntax.super(Occurrence.declaration(ast,i)) == Some{s} : Maybe<&2,Context.DeclId>} = edge
    rank_at_known(ast,ranked,i,s,edge,resolved(i,s,edge))

# [proof->req~clafer-input-wellformedness~1]
def rank_witness(+ast: Traversal.AST,valid: Input.WellFormed<ast>) ->
    &table: List<&2,Rank.Entry> -> Rank.Decreasing(ast,table):
  match valid:
    case Input.WellFormed{unique_ids,root_exists,root_origin,root_shape,parent_exists,parent_depth,parentless_abstract,nested_abstract,primitive_shape,unique_domains,targets_resolved,supers_resolved,inheritance_kind,inheritance_parent,inheritance_rank,valid_bounds,defaults,constraints_resolved}:
      +ranked: Facts.Ranked<ast> = inheritance_rank
      (Facts.ranks(ast,ranked),rank_decreasing(ast,ranked,supers_resolved))
