import Base
import ./Data.bend as Syntax
import ./Context.bend as Context
import ./Natural.bend as Natural
import ./Lists.bend as Lists
import ../../DPGraph/navigation/FiniteOrder.bend as Order
import ../../DPGraph/signature/Index.bend as Index

# Exact first-child/next-sibling presentation of finite containment. References
# and super IDs remain ordinary declaration fields; recursion never follows them.
# [impl->req~clafer-resolved-syntax~1]
type Forest is Data:
  EmptyForest{}
  Branch{+declaration: Syntax.Declaration,+children: Forest,+siblings: Forest}

type Tree is Data:
  Tree{+declaration: Syntax.Declaration,+children: Forest}

def cons(tree: Tree,rest: Forest) -> Forest:
  match tree:
    case Tree{declaration,children}: Branch{declaration,children,rest}

def of_list(trees: List<&2,Tree>) -> Forest:
  match trees:
    case []: EmptyForest{}
    case tree <> rest: cons(tree,of_list(rest))

def branch(declaration: Syntax.Declaration,children: List<&2,Tree>) -> Tree:
  Tree{declaration,of_list(children)}

def to_list(forest: Forest) -> List<&2,Tree>:
  match forest:
    case EmptyForest{}: []
    case Branch{declaration,children,siblings}: Tree{declaration,children} <> to_list(siblings)

# [proof->req~clafer-resolved-syntax~1]
def list_forest(+forest: Forest) -> {of_list(to_list(forest)) == forest : Forest}:
  match forest:
    case EmptyForest{}: {==}
    case Branch{declaration,children,siblings}:
      Equal.cong(Forest,Forest,rest => Branch{declaration,children,rest},of_list(to_list(siblings)),siblings,list_forest(siblings))

# [proof->req~clafer-resolved-syntax~1]
def forest_list(+trees: List<&2,Tree>) -> {to_list(of_list(trees)) == trees : List<&2,Tree>}:
  match trees:
    case []: {==}
    case Tree{declaration,children} <> rest:
      Equal.cong(List<&2,Tree>,List<&2,Tree>,tail => Tree{declaration,children} <> tail,to_list(of_list(rest)),rest,forest_list(rest))

# This count is structural; declaration metadata size and reference cycles do
# not change it. No bounded Nat or maximum containment depth is introduced.
def measure(forest: Forest) -> Nat:
  match forest:
    case EmptyForest{}: 0n
    case Branch{declaration,children,siblings}: Nat.add(1n+measure(children),measure(siblings))

def tree_measure(tree: Tree) -> Nat:
  match tree:
    case Tree{declaration,children}: 1n+measure(children)

# Immediate-child membership is independent of the decreasing-size theorem.
def Child(-tree: Tree,forest: Forest) -> Type:
  match forest:
    case EmptyForest{}: Empty
    case Branch{declaration,children,siblings}:
      Either<{tree == Tree{declaration,children} : Tree},Child(tree,siblings)>

# [proof->req~clafer-finite-traversal~1]
def child_le(+forest: Forest,+tree: Tree,child: Child(tree,forest)) -> Order.LE(tree_measure(tree),measure(forest)):
  match forest:
    case EmptyForest{}: Index.absurd(Order.LE(tree_measure(tree),0n),child)
    case Branch{declaration,children,siblings}:
      match child:
        case Inl{same}:
          Natural.left_transport(tree_measure(tree),1n+measure(children),Nat.add(1n+measure(children),measure(siblings)),
            Equal.cong(Tree,Nat,tree_measure,tree,Tree{declaration,children},same),
            Natural.add_left(1n+measure(children),measure(siblings)))
        case Inr{later}:
          Natural.trans(tree_measure(tree),measure(siblings),Nat.add(1n+measure(children),measure(siblings)),
            child_le(siblings,tree,later),Natural.add_right(1n+measure(children),measure(siblings)))

# Strict decrease for every immediate child, regardless of any reference edge.
# [proof->req~clafer-finite-traversal~1]
def child_smaller(+declaration: Syntax.Declaration,+children: Forest,+tree: Tree,child: Child(tree,children)) ->
    Order.LE(1n+tree_measure(tree),tree_measure(Tree{declaration,children})):
  child_le(children,tree,child)

# List-facing construction retains the same immediate-child relation.
def list_child(+children: List<&2,Tree>,+tree: Tree,member: Lists.Member(Tree,tree,children)) -> Child(tree,of_list(children)):
  match children:
    case []: Index.absurd(Child(tree,EmptyForest{}),member)
    case Tree{d,cs} <> rest:
      match member:
        case Inl{same}: Inl{same}
        case Inr{later}: Inr{list_child(rest,tree,later)}

# [proof->req~clafer-finite-traversal~1]
def branch_child_smaller(+declaration: Syntax.Declaration,+children: List<&2,Tree>,+tree: Tree,member: Lists.Member(Tree,tree,children)) ->
    Order.LE(1n+tree_measure(tree),tree_measure(branch(declaration,children))):
  child_smaller(declaration,of_list(children),tree,list_child(children,tree,member))
