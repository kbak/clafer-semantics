import Base
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/support/Core.bend as Key

# Optional indices are functions of semantic link keys, never support identities.
def At(-X: Data, -I: Data, -Y: Data, key: Fn.Code<X,I>, index: Fn.Code<I,Maybe<&2,Y>>, -x: X, -y: Y) -> Data:
  match key index:
    case Fn.Code{k} Fn.Code{i}: {i(k(x)) == Some{y} : Maybe<&2,Y>}

def or_else(-Y: Data, fallback: Y, value: Maybe<&2,Y>) -> Y:
  match value:
    case None{}: fallback
    case Some{y}: y

def some_injective(-Y: Data, -x: Y, -y: Y, eq: {Some{x} == Some{y} : Maybe<&2,Y>}) -> {x == y : Y}:
  Equal.cong(Maybe<&2,Y>,Y,or_else(Y,x),Some{x},Some{y},eq)

# Same-key representatives necessarily select the same actual arity arrow.
# [proof->req~formalcd-metamodel-disciplines~1]
def coherent(-X: Data, -I: Data, -Y: Data, +key: Fn.Code<X,I>, +index: Fn.Code<I,Maybe<&2,Y>>, -x: X, -x2: X, -y: Y, -y2: Y,
             same: Key.Same(X,I,key,x,x2), first: At(X,I,Y,key,index,x,y), second: At(X,I,Y,key,index,x2,y2)) -> {y == y2 : Y}:
  match key index:
    case Fn.Code{k} Fn.Code{i}:
      some_injective(Y,y,y2,Equal.trans(Maybe<&2,Y>,Some{y},i(k(x)),Some{y2},Equal.sym(Maybe<&2,Y>,i(k(x)),Some{y},first),
        Equal.trans(Maybe<&2,Y>,i(k(x)),i(k(x2)),Some{y2},Equal.cong(I,Maybe<&2,Y>,i,k(x),k(x2),same),second)))
