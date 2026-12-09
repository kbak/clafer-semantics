import Base
import ../vocabulary/Formula.bend as Formula
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/family/Dependent.bend as Dependent
import ../../DPGraph/family/Family.bend as Family

# SoSyM §6.1.3. The original arity-arrow type indexes each formula's
# arguments, even when different arrows have the same image. A fixed target
# action is admitted only with pointwise agreement with the full binding.
# [impl->req~formalcd-metamodel-realization~1]
def code(-F: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
         -decode: F -> Formula.Code<S,A,R,V,E>,
         -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E) ->
    Dependent.Code<F,E,f => R(Formula.symbol(S,A,R,V,E,decode(f)))>:
  Dependent.Code{evaluate}

# [impl->req~formalcd-metamodel-realization~1]
type Exact<-F: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
           -decode: F -> Formula.Code<S,A,R,V,E>,
           -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E> is Type:
  Exact{live: Dependent.Realizes(F,E,f => R(Formula.symbol(S,A,R,V,E,decode(f))),code(F,S,A,R,V,E,decode,evaluate)),
        target: @+f: F -> @+i: R(Formula.symbol(S,A,R,V,E,decode(f))) ->
          Fn.At(R(Formula.symbol(S,A,R,V,E,decode(f))),E,
            Graph.edge_code(A(Formula.symbol(S,A,R,V,E,decode(f))),R(Formula.symbol(S,A,R,V,E,decode(f))),V,E,Formula.binding(S,A,R,V,E,decode(f))),i,evaluate(f,i))}

# [proof->req~span-family-correspondence~1]
def family(-F: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
           -decode: F -> Formula.Code<S,A,R,V,E>,
           -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E,
           exact: Exact<F,S,A,R,V,E,decode,evaluate>) ->
    Family.Family<F,E,Dependent.Head<F,f => R(Formula.symbol(S,A,R,V,E,decode(f)))>>:
  match exact:
    case Exact{live,target}:
      Dependent.embed(F,E,f => R(Formula.symbol(S,A,R,V,E,decode(f))),code(F,S,A,R,V,E,decode,evaluate),live)

# [proof->req~formalcd-metamodel-realization~1]
def target_exact(-F: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
                 -decode: F -> Formula.Code<S,A,R,V,E>,
                 -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E,
                 exact: Exact<F,S,A,R,V,E,decode,evaluate>, +f: F, +i: R(Formula.symbol(S,A,R,V,E,decode(f)))) ->
    Fn.At(R(Formula.symbol(S,A,R,V,E,decode(f))),E,
      Graph.edge_code(A(Formula.symbol(S,A,R,V,E,decode(f))),R(Formula.symbol(S,A,R,V,E,decode(f))),V,E,Formula.binding(S,A,R,V,E,decode(f))),i,evaluate(f,i)):
  match exact:
    case Exact{live,target}:
      target(f,i)
