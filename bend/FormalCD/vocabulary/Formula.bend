import Base
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph

# B.4 Definitions 7–8: complete formulas retain their symbol and both binding
# actions. Equality ignores proof certificates, never isolated vertices.
# [impl->req~formalcd-signature-extension~1]
type Code<-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data> is Data:
  Formula{+symbol: S, +binding: Graph.Code<A(symbol),R(symbol),V,E>}

def symbol(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data, f: Code<S,A,R,V,E>) -> S:
  match f:
    case Formula{p,b}:
      p

def binding(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data, f: Code<S,A,R,V,E>) ->
    Graph.Code<A(symbol(S,A,R,V,E,f)),R(symbol(S,A,R,V,E,f)),V,E>:
  match f:
    case Formula{p,b}:
      b

def cast(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
         -p: S, -q: S, same: {p == q : S}, b: Graph.Code<A(p),R(p),V,E>) -> Graph.Code<A(q),R(q),V,E>:
  %same : Graph.Code<A(_),R(_),V,E>
  b

def Same(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data, f: Code<S,A,R,V,E>, g: Code<S,A,R,V,E>) -> Type:
  match f g:
    case Formula{p,b} Formula{q,c}:
      &same: {p == q : S} -> Graph.Same(A(q),R(q),V,E,cast(S,A,R,V,E,p,q,same,b),c)

# [proof->req~formalcd-signature-extension~1]
def refl(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data, +f: Code<S,A,R,V,E>) -> Same(S,A,R,V,E,f,f):
  match f:
    case Formula{p,b}:
      ({==},Graph.refl(A(p),R(p),V,E,b))

def Valid(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, arity: @p: S -> Graph.Shape<A(p),R(p)>,
          -V: Data, -E: Data, +target: Graph.Shape<V,E>, +f: Code<S,A,R,V,E>) -> Type:
  Graph.Valid(A(symbol(S,A,R,V,E,f)),R(symbol(S,A,R,V,E,f)),V,E,arity(symbol(S,A,R,V,E,f)),target,binding(S,A,R,V,E,f))

type Certified<-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>,
               -V: Data, -E: Data, -target: Graph.Shape<V,E>> is Type:
  Certified{+code: Code<S,A,R,V,E>, valid: Valid(S,A,R,arity,V,E,target,code)}

# [impl->req~formula-translation~1]
def translate(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data, -W: Data, -F: Data,
              formula: Code<S,A,R,V,E>, map: Graph.Code<V,E,W,F>) -> Code<S,A,R,W,F>:
  match formula:
    case Formula{p,b}:
      Formula{p,Graph.compose(A(p),R(p),V,E,W,F,b,map)}

# [proof->req~formula-translation~1]
def translate_symbol(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data, -W: Data, -F: Data,
                     +formula: Code<S,A,R,V,E>, +map: Graph.Code<V,E,W,F>) ->
    {symbol(S,A,R,W,F,translate(S,A,R,V,E,W,F,formula,map)) == symbol(S,A,R,V,E,formula) : S}:
  match formula:
    case Formula{p,b}:
      {==}

# A symbol transport changes only the index; every original action is retained.
# [proof->req~formalcd-signature-extension~1]
def cast_valid(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
               -arity: @p: S -> Graph.Shape<A(p),R(p)>, -V: Data, -E: Data, -target: Graph.Shape<V,E>,
               -p: S, -q: S, +same: {p == q : S}, +b: Graph.Code<A(p),R(p),V,E>,
               valid: Graph.Valid(A(p),R(p),V,E,arity(p),target,b)) ->
    Graph.Valid(A(q),R(q),V,E,arity(q),target,cast(S,A,R,V,E,p,q,same,b)):
  %h@same : Graph.Valid(A(_),R(_),V,E,arity(_),target,cast(S,A,R,V,E,p,_,h,b))
  valid
