import Base
import ./Data.bend as Syntax
import ./Context.bend as Context
import ./Forest.bend as Forest
import ./Lists.bend as Lists
import ./Natural.bend as Natural
import ../../DPGraph/signature/Index.bend as Index

# Preorder locations retain the entire declaration and the actual containment
# parent/depth. Neither reference targets nor supers enter this recursion.
type Located is Data:
  Located{+declaration: Syntax.Declaration,+parent: Maybe<&2,Context.DeclId>,+depth: Nat}

def declaration(entry: Located) -> Syntax.Declaration:
  match entry:
    case Located{declaration,parent,depth}: declaration

def parent(entry: Located) -> Maybe<&2,Context.DeclId>:
  match entry:
    case Located{declaration,parent,depth}: parent

def depth(entry: Located) -> Nat:
  match entry:
    case Located{declaration,parent,depth}: depth

# [impl->req~clafer-finite-traversal~1]
def entries(forest: Forest.Forest,+parent: Maybe<&2,Context.DeclId>,+depth: Nat) -> List<&2,Located>:
  match forest:
    case Forest.EmptyForest{}: []
    case Forest.Branch{declaration,children,siblings}:
      Located{declaration,parent,depth} <>
        List.append(&2,Located,entries(children,Some{Syntax.id(declaration)},1n+depth),entries(siblings,parent,depth))

def tree_entries(tree: Forest.Tree,+parent: Maybe<&2,Context.DeclId>,+depth: Nat) -> List<&2,Located>:
  match tree:
    case Forest.Tree{declaration,children}:
      Located{declaration,parent,depth} <> entries(children,Some{Syntax.id(declaration)},1n+depth)

# [proof->req~clafer-finite-traversal~1]
def entries_empty(+parent: Maybe<&2,Context.DeclId>,+depth: Nat) -> {entries(Forest.EmptyForest{},parent,depth) == [] : List<&2,Located>}:
  {==}

# Complete recursion equation includes both child and sibling traversals.
# [proof->req~clafer-finite-traversal~1]
def entries_branch(+d: Syntax.Declaration,+children: Forest.Forest,+siblings: Forest.Forest,+parent: Maybe<&2,Context.DeclId>,+depth: Nat) ->
    {entries(Forest.Branch{d,children,siblings},parent,depth) == Located{d,parent,depth} <> List.append(&2,Located,entries(children,Some{Syntax.id(d)},1n+depth),entries(siblings,parent,depth)) : List<&2,Located>}:
  {==}

# [proof->req~clafer-finite-traversal~1]
def entries_cons(+tree: Forest.Tree,+siblings: Forest.Forest,+parent: Maybe<&2,Context.DeclId>,+depth: Nat) ->
    {entries(Forest.cons(tree,siblings),parent,depth) == List.append(&2,Located,tree_entries(tree,parent,depth),entries(siblings,parent,depth)) : List<&2,Located>}:
  match tree:
    case Forest.Tree{declaration,children}: {==}

# [proof->req~clafer-finite-traversal~1]
def entries_length(+forest: Forest.Forest,+parent: Maybe<&2,Context.DeclId>,+depth: Nat) ->
    {List.length(&2,Located,entries(forest,parent,depth)) == Forest.measure(forest) : Nat}:
  match forest:
    case Forest.EmptyForest{}: {==}
    case Forest.Branch{declaration,children,siblings}:
      Equal.trans(Nat,List.length(&2,Located,entries(forest,parent,depth)),
        1n+Nat.add(List.length(&2,Located,entries(children,Some{Syntax.id(declaration)},1n+depth)),List.length(&2,Located,entries(siblings,parent,depth))),Forest.measure(forest),
        Equal.cong(Nat,Nat,n => 1n+n,
          List.length(&2,Located,List.append(&2,Located,entries(children,Some{Syntax.id(declaration)},1n+depth),entries(siblings,parent,depth))),
          Nat.add(List.length(&2,Located,entries(children,Some{Syntax.id(declaration)},1n+depth)),List.length(&2,Located,entries(siblings,parent,depth))),
          Lists.length_append(Located,entries(children,Some{Syntax.id(declaration)},1n+depth),entries(siblings,parent,depth))),
        Equal.cong(Nat,Nat,n => 1n+n,
          Nat.add(List.length(&2,Located,entries(children,Some{Syntax.id(declaration)},1n+depth)),List.length(&2,Located,entries(siblings,parent,depth))),Nat.add(Forest.measure(children),Forest.measure(siblings)),
          Natural.add_congr(List.length(&2,Located,entries(children,Some{Syntax.id(declaration)},1n+depth)),Forest.measure(children),List.length(&2,Located,entries(siblings,parent,depth)),Forest.measure(siblings),
            entries_length(children,Some{Syntax.id(declaration)},1n+depth),entries_length(siblings,parent,depth))))

# The root identifier is retained metadata. Existence and root shape belong to
# the later AST well-formedness contract, not to raw traversal.
# [impl->req~clafer-resolved-syntax~1]
type AST is Data:
  AST{+root: Context.DeclId,+trees: List<&2,Forest.Tree>}

def ast_root(ast: AST) -> Context.DeclId:
  match ast:
    case AST{root,trees}: root

def ast_trees(ast: AST) -> List<&2,Forest.Tree>:
  match ast:
    case AST{root,trees}: trees

def ast_entries(ast: AST) -> List<&2,Located>:
  match ast:
    case AST{root,trees}: entries(Forest.of_list(trees),None{},0n)

def Occurrence(ast: AST) -> Data:
  Lists.At(Located,ast_entries(ast))

def at(+ast: AST,i: Occurrence(ast)) -> Located:
  Lists.get(Located,ast_entries(ast),i)

def Known(+ast: AST,-id: Context.DeclId) -> Type:
  &entry: Located -> Lists.Member(Located,entry,ast_entries(ast)) & {Syntax.id(declaration(entry)) == id : Context.DeclId}

# [proof->req~clafer-finite-traversal~1]
def every_entry(+ast: AST,+entry: Located,member: Lists.Member(Located,entry,ast_entries(ast))) ->
    &i: Occurrence(ast) -> {at(ast,i) == entry : Located}:
  Lists.every_member(Located,ast_entries(ast),entry,member)

# [proof->req~clafer-finite-traversal~1]
def at_member(+ast: AST,+i: Occurrence(ast)) -> Lists.Member(Located,at(ast,i),ast_entries(ast)):
  Lists.indexed_member(Located,ast_entries(ast),i)

# [proof->req~clafer-finite-traversal~1]
def at_exact(+ast: AST,+i: Occurrence(ast)) -> {List.get(&2,Located,ast_entries(ast),Index.value(List.length(&2,Located,ast_entries(ast)),i)) == Some{at(ast,i)} : Maybe<&2,Located>}:
  Lists.get_exact(Located,ast_entries(ast),i)
