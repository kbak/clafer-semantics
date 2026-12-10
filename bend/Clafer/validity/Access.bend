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

# Accessibility refers to the actual resolved relations. Its predecessor is
# supplied by a real parent/super equality; natural bounds justify recursion.
# [impl->req~clafer-finite-traversal~1]
type ParentAcc<-ast: Traversal.AST,-x: Occurrence.At(ast)> is Type:
  ParentAcc{next: @+y: Occurrence.At(ast) -> Occurrence.Parent(ast,y,x) -> ParentAcc<ast,y>}

type SuperAcc<-ast: Traversal.AST,-x: Occurrence.At(ast)> is Type:
  SuperAcc{next: @+y: Occurrence.At(ast) -> Occurrence.Super(ast,y,x) -> SuperAcc<ast,y>}

def parent_bounded(+ast: Traversal.AST,+facts: Facts.ParentFacts(ast),+bound: Nat,+x: Occurrence.At(ast),
    +fits: Order.LE(Occurrence.depth(ast,x),bound)) -> ParentAcc<ast,x>:
  match bound:
    case 0n:
      ParentAcc{y => edge => Index.absurd(ParentAcc<ast,y>,
        Natural.trans(1n+Occurrence.depth(ast,y),Occurrence.depth(ast,x),0n,Facts.parent_lower(ast,x,y,facts,edge),fits))}
    case 1n+n:
      ParentAcc{y => edge => parent_bounded(ast,facts,n,y,
        Natural.trans(1n+Occurrence.depth(ast,y),Occurrence.depth(ast,x),1n+n,Facts.parent_lower(ast,x,y,facts,edge),fits))}

# [proof->req~clafer-finite-traversal~1]
def parent_accessible(+ast: Traversal.AST,+facts: Facts.ParentFacts(ast),+x: Occurrence.At(ast)) -> ParentAcc<ast,x>:
  parent_bounded(ast,facts,Occurrence.depth(ast,x),x,Order.refl(Occurrence.depth(ast,x)))

# [proof->req~clafer-finite-traversal~1]
def parent_wellFounded(+ast: Traversal.AST,valid: Input.WellFormed<ast>) -> @+x: Occurrence.At(ast) -> ParentAcc<ast,x>:
  +facts: Facts.ParentFacts(ast) = Project.parent_depth(ast,valid)
  x => parent_accessible(ast,facts,x)

def super_bounded(+ast: Traversal.AST,+ranked: Facts.Ranked<ast>,+bound: Nat,+x: Occurrence.At(ast),
    +fits: Order.LE(Rank.value(Facts.ranks(ast,ranked),Occurrence.id(ast,x)),bound)) -> SuperAcc<ast,x>:
  match bound:
    case 0n:
      SuperAcc{y => edge => Index.absurd(SuperAcc<ast,y>,
        Natural.trans(1n+Rank.value(Facts.ranks(ast,ranked),Occurrence.id(ast,y)),Rank.value(Facts.ranks(ast,ranked),Occurrence.id(ast,x)),0n,
          Facts.super_lower(ast,Facts.ranks(ast,ranked),x,y,Facts.ranking(ast,ranked),edge),fits))}
    case 1n+n:
      SuperAcc{y => edge => super_bounded(ast,ranked,n,y,
        Natural.trans(1n+Rank.value(Facts.ranks(ast,ranked),Occurrence.id(ast,y)),Rank.value(Facts.ranks(ast,ranked),Occurrence.id(ast,x)),1n+n,
          Facts.super_lower(ast,Facts.ranks(ast,ranked),x,y,Facts.ranking(ast,ranked),edge),fits))}

# [proof->req~clafer-finite-traversal~1]
def super_accessible(+ast: Traversal.AST,+ranked: Facts.Ranked<ast>,+x: Occurrence.At(ast)) -> SuperAcc<ast,x>:
  super_bounded(ast,ranked,Rank.value(Facts.ranks(ast,ranked),Occurrence.id(ast,x)),x,Order.refl(Rank.value(Facts.ranks(ast,ranked),Occurrence.id(ast,x))))

# [proof->req~clafer-finite-traversal~1]
def super_wellFounded(+ast: Traversal.AST,valid: Input.WellFormed<ast>) -> @+x: Occurrence.At(ast) -> SuperAcc<ast,x>:
  +ranked: Facts.Ranked<ast> = Project.inheritance_rank(ast,valid)
  x => super_accessible(ast,ranked,x)

# One predecessor elimination consumes one accessibility certificate.
def parent_next(-ast: Traversal.AST,-x: Occurrence.At(ast),+y: Occurrence.At(ast),accessible: ParentAcc<ast,x>,edge: Occurrence.Parent(ast,y,x)) -> ParentAcc<ast,y>:
  match accessible:
    case ParentAcc{next}: next(y,edge)

def super_next(-ast: Traversal.AST,-x: Occurrence.At(ast),+y: Occurrence.At(ast),accessible: SuperAcc<ast,x>,edge: Occurrence.Super(ast,y,x)) -> SuperAcc<ast,y>:
  match accessible:
    case SuperAcc{next}: next(y,edge)
