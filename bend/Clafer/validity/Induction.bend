import Base
import ../syntax/Traversal.bend as Traversal
import ../syntax/Natural.bend as Natural
import ./Occurrence.bend as Occurrence
import ./Rank.bend as Rank
import ./Facts.bend as Facts
import ./WellFormed.bend as Input
import ./Project.bend as Project
import ../../DPGraph/navigation/FiniteOrder.bend as Order
import ../../DPGraph/signature/Index.bend as Index

# A step can use the induction hypothesis at an actual smaller occurrence.
# The result family is arbitrary Type, not restricted to copyable data.
def ParentStep(+ast: Traversal.AST,-P: Occurrence.At(ast) -> Type,-x: Occurrence.At(ast)) -> Type:
  (@+y: Occurrence.At(ast) -> Occurrence.Parent(ast,y,x) -> P(y)) -> P(x)

def SuperStep(+ast: Traversal.AST,-P: Occurrence.At(ast) -> Type,-x: Occurrence.At(ast)) -> Type:
  (@+y: Occurrence.At(ast) -> Occurrence.Super(ast,y,x) -> P(y)) -> P(x)

# Exact finite live-resource protocol. At positive depth there is one callable
# step and one callable source of smaller steps for each chosen predecessor.
# No P witness is stored. Every ordinary global step supplies these resources
# by recursion on the natural bound; an opaque affine callback is not copied.
# [impl->req~clafer-finite-traversal~1]
def ParentSupplies(+ast: Traversal.AST,-P: Occurrence.At(ast) -> Type,bound: Nat,-x: Occurrence.At(ast)) -> Type:
  match bound:
    case 0n: ParentStep(ast,P,x)
    case 1n+n: ParentStep(ast,P,x) & (@+y: Occurrence.At(ast) -> Occurrence.Parent(ast,y,x) -> ParentSupplies(ast,P,n,y))

def SuperSupplies(+ast: Traversal.AST,-P: Occurrence.At(ast) -> Type,bound: Nat,-x: Occurrence.At(ast)) -> Type:
  match bound:
    case 0n: SuperStep(ast,P,x)
    case 1n+n: SuperStep(ast,P,x) & (@+y: Occurrence.At(ast) -> Occurrence.Super(ast,y,x) -> SuperSupplies(ast,P,n,y))

# This recursion follows the actual relation and its proved measure decrease.
# It never searches for an edge or assumes a bounded result.
# [proof->req~clafer-finite-traversal~1]
def parent_bounded(+ast: Traversal.AST,-P: Occurrence.At(ast) -> Type,+facts: Facts.ParentFacts(ast),+bound: Nat,+x: Occurrence.At(ast),
    +fits: Order.LE(Occurrence.depth(ast,x),bound),supplies: ParentSupplies(ast,P,bound,x)) -> P(x):
  match bound:
    case 0n:
      supplies(y => edge => Index.absurd(P(y),
        Natural.trans(1n+Occurrence.depth(ast,y),Occurrence.depth(ast,x),0n,Facts.parent_lower(ast,x,y,facts,edge),fits)))
    case 1n+n:
      match supplies:
        case (step,next):
          step(y => edge =>
            +edge: Occurrence.Parent(ast,y,x) = edge
            parent_bounded(ast,P,facts,n,y,
              Natural.trans(1n+Occurrence.depth(ast,y),Occurrence.depth(ast,x),1n+n,Facts.parent_lower(ast,x,y,facts,edge),fits),next(y,edge)))

# [proof->req~clafer-finite-traversal~1]
def parent(+ast: Traversal.AST,-P: Occurrence.At(ast) -> Type,valid: Input.WellFormed<ast>,+x: Occurrence.At(ast),
    supplies: ParentSupplies(ast,P,Occurrence.depth(ast,x),x)) -> P(x):
  parent_bounded(ast,P,Project.parent_depth(ast,valid),Occurrence.depth(ast,x),x,Order.refl(Occurrence.depth(ast,x)),supplies)

# [proof->req~clafer-finite-traversal~1]
def super_bounded(+ast: Traversal.AST,-P: Occurrence.At(ast) -> Type,+ranked: Facts.Ranked<ast>,+bound: Nat,+x: Occurrence.At(ast),
    +fits: Order.LE(Rank.value(Facts.ranks(ast,ranked),Occurrence.id(ast,x)),bound),supplies: SuperSupplies(ast,P,bound,x)) -> P(x):
  match bound:
    case 0n:
      supplies(y => edge => Index.absurd(P(y),
        Natural.trans(1n+Rank.value(Facts.ranks(ast,ranked),Occurrence.id(ast,y)),Rank.value(Facts.ranks(ast,ranked),Occurrence.id(ast,x)),0n,
          Facts.super_lower(ast,Facts.ranks(ast,ranked),x,y,Facts.ranking(ast,ranked),edge),fits)))
    case 1n+n:
      match supplies:
        case (step,next):
          step(y => edge =>
            +edge: Occurrence.Super(ast,y,x) = edge
            super_bounded(ast,P,ranked,n,y,
              Natural.trans(1n+Rank.value(Facts.ranks(ast,ranked),Occurrence.id(ast,y)),Rank.value(Facts.ranks(ast,ranked),Occurrence.id(ast,x)),1n+n,
                Facts.super_lower(ast,Facts.ranks(ast,ranked),x,y,Facts.ranking(ast,ranked),edge),fits),next(y,edge)))

# A concrete ranked certificate is a projection of complete input validity;
# the result takes exactly the corresponding finite callable supply.
# [proof->req~clafer-finite-traversal~1]
def super(+ast: Traversal.AST,-P: Occurrence.At(ast) -> Type,+ranked: Facts.Ranked<ast>,+x: Occurrence.At(ast),
    supplies: SuperSupplies(ast,P,Rank.value(Facts.ranks(ast,ranked),Occurrence.id(ast,x)),x)) -> P(x):
  super_bounded(ast,P,ranked,Rank.value(Facts.ranks(ast,ranked),Occurrence.id(ast,x)),x,
    Order.refl(Rank.value(Facts.ranks(ast,ranked),Occurrence.id(ast,x))),supplies)

# [proof->req~clafer-finite-traversal~1]
def super_from_valid(+ast: Traversal.AST,-P: Occurrence.At(ast) -> Type,valid: Input.WellFormed<ast>,+x: Occurrence.At(ast)) ->
    &ranked: Facts.Ranked<ast> -> SuperSupplies(ast,P,Rank.value(Facts.ranks(ast,ranked),Occurrence.id(ast,x)),x) -> P(x):
  +ranked: Facts.Ranked<ast> = Project.inheritance_rank(ast,valid)
  (ranked,supplies => super(ast,P,ranked,x,supplies))
