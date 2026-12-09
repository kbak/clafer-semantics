import Base
import ../syntax/Context.bend as Context
import ../syntax/Data.bend as Syntax
import ../syntax/Lists.bend as Lists
import ../syntax/Traversal.bend as Traversal
import ../../DPGraph/signature/Index.bend as Index

# The domain is every actual preorder occurrence, not a selected set of IDs.
def At(+ast: Traversal.AST) -> Data:
  Traversal.Occurrence(ast)

def entry(+ast: Traversal.AST,i: At(ast)) -> Traversal.Located:
  Traversal.at(ast,i)

def declaration(+ast: Traversal.AST,i: At(ast)) -> Syntax.Declaration:
  Traversal.declaration(entry(ast,i))

def id(+ast: Traversal.AST,i: At(ast)) -> Context.DeclId:
  Syntax.id(declaration(ast,i))

def parent(+ast: Traversal.AST,i: At(ast)) -> Maybe<&2,Context.DeclId>:
  Traversal.parent(entry(ast,i))

def depth(+ast: Traversal.AST,i: At(ast)) -> Nat:
  Traversal.depth(entry(ast,i))

def ids(entries: List<&2,Traversal.Located>) -> List<&2,Context.DeclId>:
  match entries:
    case []: []
    case x <> rest: Syntax.id(Traversal.declaration(x)) <> ids(rest)

# [impl->req~clafer-input-wellformedness~1]
def Known(+ast: Traversal.AST,-value: Context.DeclId) -> Type:
  &i: At(ast) -> {id(ast,i) == value : Context.DeclId}

def known_member(+ast: Traversal.AST,-value: Context.DeclId,known: Known(ast,value)) -> Traversal.Known(ast,value):
  match known:
    case (i,equal):
      +i: At(ast) = i
      (entry(ast,i),(Traversal.at_member(ast,i),equal))

def known_indexed(+ast: Traversal.AST,+value: Context.DeclId,+located: Traversal.Located,
    equal: {Syntax.id(Traversal.declaration(located)) == value : Context.DeclId},
    indexed: &i: At(ast) -> {entry(ast,i) == located : Traversal.Located}) -> Known(ast,value):
  match indexed:
    case (i,same): (i,Equal.trans(Context.DeclId,id(ast,i),Syntax.id(Traversal.declaration(located)),value,
      Equal.cong(Traversal.Located,Context.DeclId,x => Syntax.id(Traversal.declaration(x)),entry(ast,i),located,same),equal))

# [proof->req~clafer-finite-traversal~1]
def known_occurrence(+ast: Traversal.AST,+value: Context.DeclId,known: Traversal.Known(ast,value)) -> Known(ast,value):
  match known:
    case (located,(member,equal)):
      +located: Traversal.Located = located
      known_indexed(ast,value,located,equal,Traversal.every_entry(ast,located,member))

def option_id(+ast: Traversal.AST,chosen: Maybe<&2,At(ast)>) -> Maybe<&2,Context.DeclId>:
  match chosen:
    case None{}: None{}
    case Some{i}: Some{id(ast,i)}

def option_decl(+ast: Traversal.AST,chosen: Maybe<&2,At(ast)>) -> Maybe<&2,Syntax.Declaration>:
  match chosen:
    case None{}: None{}
    case Some{i}: Some{declaration(ast,i)}

def Constraints(+ast: Traversal.AST,+i: At(ast)) -> Data:
  Lists.At(Context.Constraint,Syntax.constraints(declaration(ast,i)))

def constraint(+ast: Traversal.AST,+i: At(ast),j: Constraints(ast,i)) -> Context.Constraint:
  Lists.get(Context.Constraint,Syntax.constraints(declaration(ast,i)),j)

# Relations retain the direction used by ordinary well-founded recursion:
# first argument is the smaller parent/super, second is the child/subtype.
# [impl->req~clafer-finite-traversal~1]
def Parent(+ast: Traversal.AST,-p: At(ast),-d: At(ast)) -> Data:
  {parent(ast,d) == Some{id(ast,p)} : Maybe<&2,Context.DeclId>}

def Super(+ast: Traversal.AST,-s: At(ast),-d: At(ast)) -> Data:
  {Syntax.super(declaration(ast,d)) == Some{id(ast,s)} : Maybe<&2,Context.DeclId>}
