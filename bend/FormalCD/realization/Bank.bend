import Base
import ../vocabulary/Formula.bend as Formula
import ../../DPGraph/semantic/Graph.bend as Graph

# SoSyM §6.1.3 / Appendix 2 Definition 8. Formula objects are semantic
# identities of the complete effective bank, not authored occurrences.
# The chosen decoder is fixed; live evidence only evaluates that same decoder.
# [impl->req~formalcd-metamodel-realization~1]
type Exact<-F: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
           -arity: @p: S -> Graph.Shape<A(p),R(p)>, -V: Data, -E: Data,
           -shape: Graph.Shape<V,E>, -decode: F -> Formula.Code<S,A,R,V,E>,
           -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type> is Type:
  Exact{live: @+f: F -> (&c: Formula.Code<S,A,R,V,E> -> {c == decode(f) : Formula.Code<S,A,R,V,E>}),
        admitted: @+f: F -> (Formula.Valid(S,A,R,arity,V,E,shape,decode(f)) &
          P(Formula.symbol(S,A,R,V,E,decode(f)),Formula.binding(S,A,R,V,E,decode(f)))),
        covers: @+c: Formula.Code<S,A,R,V,E> -> Formula.Valid(S,A,R,arity,V,E,shape,c) ->
          P(Formula.symbol(S,A,R,V,E,c),Formula.binding(S,A,R,V,E,c)) ->
          (&f: F -> Formula.Same(S,A,R,V,E,decode(f),c)),
        unique: @+f: F -> @+g: F -> Formula.Same(S,A,R,V,E,decode(f),decode(g)) -> {f == g : F}}

# [proof->req~formalcd-formula-identity~1]
def identity_refl(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
                  -c: Formula.Code<S,A,R,V,E>, live: &v: Formula.Code<S,A,R,V,E> -> {v == c : Formula.Code<S,A,R,V,E>}) -> Formula.Same(S,A,R,V,E,c,c):
  match live:
    case (v,path):
      %path : Formula.Same(S,A,R,V,E,_,_)
      Formula.refl(S,A,R,V,E,v)

# [proof->req~formalcd-formula-identity~1]
def identity_forward(-F: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
                     -decode: F -> Formula.Code<S,A,R,V,E>, -f: F, -g: F, path: {f == g : F},
                     live: &v: Formula.Code<S,A,R,V,E> -> {v == decode(f) : Formula.Code<S,A,R,V,E>}) ->
    Formula.Same(S,A,R,V,E,decode(f),decode(g)):
  %path : Formula.Same(S,A,R,V,E,decode(f),decode(_))
  identity_refl(S,A,R,V,E,decode(f),live)

# [proof->req~formalcd-formula-identity~1]
def identity_of_keys(-F: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
             -arity: @p: S -> Graph.Shape<A(p),R(p)>, -V: Data, -E: Data,
             -shape: Graph.Shape<V,E>, -decode: F -> Formula.Code<S,A,R,V,E>,
             -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type, proof: Exact<F,S,A,R,arity,V,E,shape,decode,P>,
                     +f: F, -g: F, path: {f == g : F}) -> Formula.Same(S,A,R,V,E,decode(f),decode(g)):
  match proof:
    case Exact{live,admitted,covers,unique}:
      identity_forward(F,S,A,R,V,E,decode,f,g,path,live(f))

# [proof->req~formalcd-formula-identity~1]
def keys_of_identity(-F: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
             -arity: @p: S -> Graph.Shape<A(p),R(p)>, -V: Data, -E: Data,
             -shape: Graph.Shape<V,E>, -decode: F -> Formula.Code<S,A,R,V,E>,
             -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type, proof: Exact<F,S,A,R,arity,V,E,shape,decode,P>,
                     +f: F, +g: F, same: Formula.Same(S,A,R,V,E,decode(f),decode(g))) -> {f == g : F}:
  match proof:
    case Exact{live,admitted,covers,unique}:
      unique(f,g,same)

# [proof->req~formalcd-metamodel-realization~1]
def registered(-F: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
             -arity: @p: S -> Graph.Shape<A(p),R(p)>, -V: Data, -E: Data,
             -shape: Graph.Shape<V,E>, -decode: F -> Formula.Code<S,A,R,V,E>,
             -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type, proof: Exact<F,S,A,R,arity,V,E,shape,decode,P>, +f: F) ->
    Formula.Valid(S,A,R,arity,V,E,shape,decode(f)) & P(Formula.symbol(S,A,R,V,E,decode(f)),Formula.binding(S,A,R,V,E,decode(f))):
  match proof:
    case Exact{live,admitted,covers,unique}:
      admitted(f)

# [proof->req~formalcd-metamodel-realization~1]
def complete(-F: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
             -arity: @p: S -> Graph.Shape<A(p),R(p)>, -V: Data, -E: Data,
             -shape: Graph.Shape<V,E>, -decode: F -> Formula.Code<S,A,R,V,E>,
             -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type, proof: Exact<F,S,A,R,arity,V,E,shape,decode,P>,
             +c: Formula.Code<S,A,R,V,E>, valid: Formula.Valid(S,A,R,arity,V,E,shape,c),
             member: P(Formula.symbol(S,A,R,V,E,c),Formula.binding(S,A,R,V,E,c))) ->
    &f: F -> Formula.Same(S,A,R,V,E,decode(f),c):
  match proof:
    case Exact{live,admitted,covers,unique}:
      covers(c,valid,member)
