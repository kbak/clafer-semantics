import Base
import ./Data.bend as Syntax
import ./Forest.bend as Forest
import ../../DPGraph/semantic/Function.bend as Fn

# One fixed mathematical algebra, whose inputs are a declaration and the
# already-computed ordered child results. Live callbacks are separate evidence.
type Input<-A: Data> is Data:
  Input{+declaration: Syntax.Declaration,+children: List<&2,A>}

# Independent relational meaning of a child-first fold. This records the
# algebra equation and both recursive results, not a call to the evaluator.
# [impl->req~clafer-finite-traversal~1]
def Folded(-A: Data,+algebra: Fn.Code<Input<A>,A>,forest: Forest.Forest,-values: List<&2,A>) -> Type:
  match forest:
    case Forest.EmptyForest{}: {values == [] : List<&2,A>}
    case Forest.Branch{declaration,children,siblings}:
      &child_values: List<&2,A> -> &rest_values: List<&2,A> -> &head: A ->
        Folded(A,algebra,children,child_values) &
        (Folded(A,algebra,siblings,rest_values) &
         (Fn.At(Input<A>,A,algebra,Input{declaration,child_values},head) & {values == head <> rest_values : List<&2,A>}))

# One callable realization of the SAME algebra for every actual node. These
# resources contain no subtree answers or correctness premise about the fold.
# Every ordinary algebra supplies this finite packet; no native copying of an
# opaque affine function is asserted.
# [impl->req~clafer-finite-traversal~1]
def Supplies(-A: Data,+algebra: Fn.Code<Input<A>,A>,forest: Forest.Forest) -> Type:
  match forest:
    case Forest.EmptyForest{}: Unit
    case Forest.Branch{declaration,children,siblings}:
      Supplies(A,algebra,children) & (Supplies(A,algebra,siblings) & Fn.Realizes(Input<A>,A,algebra))

type FoldResult<-A: Data,-algebra: Fn.Code<Input<A>,A>,-forest: Forest.Forest> is Type:
  FoldResult{+values: List<&2,A>,meaning: Folded(A,algebra,forest,values)}

def values(-A: Data,-algebra: Fn.Code<Input<A>,A>,-forest: Forest.Forest,result: FoldResult<A,algebra,forest>) -> List<&2,A>:
  match result:
    case FoldResult{values,meaning}: values

def result_meaning(-A: Data,-algebra: Fn.Code<Input<A>,A>,-forest: Forest.Forest,result: FoldResult<A,algebra,forest>) -> Folded(A,algebra,forest,values(A,algebra,forest,result)):
  match result:
    case FoldResult{values,meaning}: meaning

def finish(-A: Data,+algebra: Fn.Code<Input<A>,A>,+declaration: Syntax.Declaration,+children: Forest.Forest,+siblings: Forest.Forest,
    +child_values: List<&2,A>,+rest_values: List<&2,A>,
    children_meaning: Folded(A,algebra,children,child_values),siblings_meaning: Folded(A,algebra,siblings,rest_values),
    applied: Fn.RealizationAt(Input<A>,A,algebra,Input{declaration,child_values})) -> FoldResult<A,algebra,Forest.Branch{declaration,children,siblings}>:
  match algebra:
    case Fn.Code{evaluate}:
      match applied:
        case (head,equation):
          +head: A = head
          FoldResult{head <> rest_values,(child_values,rest_values,head,(children_meaning,(siblings_meaning,(equation,{==}))))}

def join(-A: Data,+algebra: Fn.Code<Input<A>,A>,+declaration: Syntax.Declaration,+children: Forest.Forest,+siblings: Forest.Forest,
    child_result: FoldResult<A,algebra,children>,rest_result: FoldResult<A,algebra,siblings>,action: Fn.Realizes(Input<A>,A,algebra)) -> FoldResult<A,algebra,Forest.Branch{declaration,children,siblings}>:
  match child_result rest_result:
    case FoldResult{child_values,child_meaning} FoldResult{rest_values,rest_meaning}:
      +child_values: List<&2,A> = child_values
      finish(A,algebra,declaration,children,siblings,child_values,rest_values,child_meaning,rest_meaning,action(Input{declaration,child_values}))

# Structural recursive calls visit only actual smaller containment subforests.
# The parent action receives all child results in order.
# [impl->req~clafer-finite-traversal~1]
def run(-A: Data,+forest: Forest.Forest,+algebra: Fn.Code<Input<A>,A>,supplies: Supplies(A,algebra,forest)) -> FoldResult<A,algebra,forest>:
  match forest:
    case Forest.EmptyForest{}: FoldResult{[],{==}}
    case Forest.Branch{declaration,children,siblings}:
      match supplies:
        case (child_supplies,(rest_supplies,action)):
          join(A,algebra,declaration,children,siblings,run(A,children,algebra,child_supplies),run(A,siblings,algebra,rest_supplies),action)

# [proof->req~clafer-finite-traversal~1]
def run_correct(-A: Data,+forest: Forest.Forest,+algebra: Fn.Code<Input<A>,A>,supplies: Supplies(A,algebra,forest)) ->
    Folded(A,algebra,forest,values(A,algebra,forest,run(A,forest,algebra,supplies))):
  result_meaning(A,algebra,forest,run(A,forest,algebra,supplies))

# [proof->req~clafer-finite-traversal~1]
def empty_equation(-A: Data,+algebra: Fn.Code<Input<A>,A>) ->
    {values(A,algebra,Forest.EmptyForest{},run(A,Forest.EmptyForest{},algebra,Unit{})) == [] : List<&2,A>}:
  {==}

# [proof->req~clafer-finite-traversal~1]
def branch_equation(-A: Data,+algebra: Fn.Code<Input<A>,A>,+d: Syntax.Declaration,+children: Forest.Forest,+siblings: Forest.Forest,
    child_supplies: Supplies(A,algebra,children),rest_supplies: Supplies(A,algebra,siblings),action: Fn.Realizes(Input<A>,A,algebra)) ->
    {values(A,algebra,Forest.Branch{d,children,siblings},run(A,Forest.Branch{d,children,siblings},algebra,(child_supplies,(rest_supplies,action)))) ==
      values(A,algebra,Forest.Branch{d,children,siblings},join(A,algebra,d,children,siblings,run(A,children,algebra,child_supplies),run(A,siblings,algebra,rest_supplies),action)) : List<&2,A>}:
  {==}

# Tree folds use the same actual child-first meaning and finite resource supply.
def TreeFolded(-A: Data,+algebra: Fn.Code<Input<A>,A>,tree: Forest.Tree,-value: A) -> Type:
  match tree:
    case Forest.Tree{declaration,children}:
      &child_values: List<&2,A> -> Folded(A,algebra,children,child_values) & Fn.At(Input<A>,A,algebra,Input{declaration,child_values},value)

def TreeSupplies(-A: Data,+algebra: Fn.Code<Input<A>,A>,tree: Forest.Tree) -> Type:
  match tree:
    case Forest.Tree{declaration,children}: Supplies(A,algebra,children) & Fn.Realizes(Input<A>,A,algebra)

type TreeResult<-A: Data,-algebra: Fn.Code<Input<A>,A>,-tree: Forest.Tree> is Type:
  TreeResult{+value: A,meaning: TreeFolded(A,algebra,tree,value)}

def tree_value(-A: Data,-algebra: Fn.Code<Input<A>,A>,-tree: Forest.Tree,result: TreeResult<A,algebra,tree>) -> A:
  match result:
    case TreeResult{value,meaning}: value

def tree_meaning(-A: Data,-algebra: Fn.Code<Input<A>,A>,-tree: Forest.Tree,result: TreeResult<A,algebra,tree>) -> TreeFolded(A,algebra,tree,tree_value(A,algebra,tree,result)):
  match result:
    case TreeResult{value,meaning}: meaning

def tree_finish(-A: Data,+algebra: Fn.Code<Input<A>,A>,+d: Syntax.Declaration,+children: Forest.Forest,+child_values: List<&2,A>,
    child_meaning: Folded(A,algebra,children,child_values),applied: Fn.RealizationAt(Input<A>,A,algebra,Input{d,child_values})) -> TreeResult<A,algebra,Forest.Tree{d,children}>:
  match algebra:
    case Fn.Code{evaluate}:
      match applied:
        case (head,equation): TreeResult{head,(child_values,(child_meaning,equation))}

def tree_join(-A: Data,+algebra: Fn.Code<Input<A>,A>,+d: Syntax.Declaration,+children: Forest.Forest,
    child_result: FoldResult<A,algebra,children>,action: Fn.Realizes(Input<A>,A,algebra)) -> TreeResult<A,algebra,Forest.Tree{d,children}>:
  match child_result:
    case FoldResult{child_values,child_meaning}:
      +child_values: List<&2,A> = child_values
      tree_finish(A,algebra,d,children,child_values,child_meaning,action(Input{d,child_values}))

# [impl->req~clafer-finite-traversal~1]
def tree_run(-A: Data,+tree: Forest.Tree,+algebra: Fn.Code<Input<A>,A>,supplies: TreeSupplies(A,algebra,tree)) -> TreeResult<A,algebra,tree>:
  match tree:
    case Forest.Tree{d,children}:
      match supplies:
        case (child_supplies,action): tree_join(A,algebra,d,children,run(A,children,algebra,child_supplies),action)

# [proof->req~clafer-finite-traversal~1]
def tree_correct(-A: Data,+tree: Forest.Tree,+algebra: Fn.Code<Input<A>,A>,supplies: TreeSupplies(A,algebra,tree)) ->
    TreeFolded(A,algebra,tree,tree_value(A,algebra,tree,tree_run(A,tree,algebra,supplies))):
  tree_meaning(A,algebra,tree,tree_run(A,tree,algebra,supplies))

# [proof->req~clafer-finite-traversal~1]
def tree_equation(-A: Data,+algebra: Fn.Code<Input<A>,A>,+d: Syntax.Declaration,+children: Forest.Forest,
    child_supplies: Supplies(A,algebra,children),action: Fn.Realizes(Input<A>,A,algebra)) ->
    {tree_value(A,algebra,Forest.Tree{d,children},tree_run(A,Forest.Tree{d,children},algebra,(child_supplies,action))) ==
     tree_value(A,algebra,Forest.Tree{d,children},tree_join(A,algebra,d,children,run(A,children,algebra,child_supplies),action)) : A}:
  {==}
