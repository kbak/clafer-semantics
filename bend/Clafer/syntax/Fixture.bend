import Base
import ./Context.bend as Context
import ./Data.bend as Syntax
import ./SourceFixture.bend as Source
import ./Forest.bend as Forest
import ./Traversal.bend as Traversal
import ./Fold.bend as Fold
import ./Lists.bend as Lists
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/signature/Index.bend as Index

# [impl->req~clafer-finite-traversal~1]
def children() -> Forest.Forest:
  Forest.Branch{Source.first(),Forest.Branch{Source.leaf(),Forest.EmptyForest{},Forest.EmptyForest{}},Forest.Branch{Source.second(),Forest.EmptyForest{},Forest.EmptyForest{}}}

def tree() -> Forest.Tree:
  Forest.Tree{Source.root(),children()}

def forest() -> Forest.Forest:
  Forest.Branch{Source.root(),children(),Forest.EmptyForest{}}

def ast() -> Traversal.AST:
  Traversal.AST{Context.DeclId{0n},[tree()]}

def entries() -> List<&2,Traversal.Located>:
  Traversal.ast_entries(ast())

# Full declarations, parents and depths, including every original child.
# [proof->req~clafer-finite-traversal~1]
def preorder() -> {entries() == [Traversal.Located{Source.root(),None{},0n},Traversal.Located{Source.first(),Some{Context.DeclId{0n}},1n},Traversal.Located{Source.leaf(),Some{Context.DeclId{1n}},2n},Traversal.Located{Source.second(),Some{Context.DeclId{0n}},1n}] : List<&2,Traversal.Located>}:
  {==}

def third() -> Traversal.Located:
  Traversal.at(ast(),Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}})

def fourth() -> Traversal.Located:
  Traversal.at(ast(),Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}})

def third_exact() -> {third() == Traversal.Located{Source.leaf(),Some{Context.DeclId{1n}},2n} : Traversal.Located}:
  {==}

def fourth_exact() -> {fourth() == Traversal.Located{Source.second(),Some{Context.DeclId{0n}},1n} : Traversal.Located}:
  {==}

def flatten(values: List<&2,List<&2,Nat>>) -> List<&2,Nat>:
  match values:
    case []: []
    case head <> rest: List.append(&2,Nat,head,flatten(rest))

# The algebra is callable at every actual node and receives the ordered results
# of all its children. No input contains any precomputed subtree result.
def evaluate(input: Fold.Input<List<&2,Nat>>) -> List<&2,Nat>:
  match input:
    case Fold.Input{declaration,children}:
      List.append(&2,Nat,flatten(children),[Context.decl_value(Syntax.id(declaration))])

def algebra() -> Fn.Code<Fold.Input<List<&2,Nat>>,List<&2,Nat>>:
  Fn.Code{evaluate}

def callable() -> Fn.Realizes(Fold.Input<List<&2,Nat>>,List<&2,Nat>,algebra()):
  input => (evaluate(input),{==})

def supplies(+forest: Forest.Forest) -> Fold.Supplies(List<&2,Nat>,algebra(),forest):
  match forest:
    case Forest.EmptyForest{}: Unit{}
    case Forest.Branch{declaration,children,siblings}:
      (supplies(children),(supplies(siblings),callable()))

def postorder() -> List<&2,Nat>:
  Fold.tree_value(List<&2,Nat>,algebra(),tree(),Fold.tree_run(List<&2,Nat>,tree(),algebra(),(supplies(children()),callable())))

# [proof->req~clafer-finite-traversal~1]
def postorder_exact() -> {postorder() == [3n,1n,2n,0n] : List<&2,Nat>}:
  {==}

def postorder_meaning() -> Fold.TreeFolded(List<&2,Nat>,algebra(),tree(),postorder()):
  Fold.tree_correct(List<&2,Nat>,tree(),algebra(),(supplies(children()),callable()))

def scope_first() -> Context.DeclId:
  Lists.get(Context.DeclId,Context.constraint_scope(Source.constraint()),Index.ZeroIndex{})

def scope_last() -> Context.DeclId:
  Lists.get(Context.DeclId,Context.constraint_scope(Source.constraint()),Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}})

def domain_first() -> Context.DeclId:
  Lists.get(Context.DeclId,Context.binder_domain(Source.binder()),Index.ZeroIndex{})

def domain_last() -> Context.DeclId:
  Lists.get(Context.DeclId,Context.binder_domain(Source.binder()),Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}})

# [proof->req~clafer-constraint-boundary~1]
def repeated_scope_indices() -> {scope_first() == scope_last() : Context.DeclId}:
  {==}

def repeated_domain_indices() -> {domain_first() == domain_last() : Context.DeclId}:
  {==}
