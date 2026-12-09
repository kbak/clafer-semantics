import Base
import ../vocabulary/Formula.bend as Formula
import ../../DPGraph/semantic/Graph.bend as Graph

# The existing raw formula description retains the symbol and every binding
# action. Admission only supplies the missing incidence/evaluation certificate.
# [impl->req~formalcd-formula-identity~1]
def reconstruct(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
                -arity: @p: S -> Graph.Shape<A(p),R(p)>, -V: Data, -E: Data, +target: Graph.Shape<V,E>,
                +candidate: Formula.Code<S,A,R,V,E>, valid: Formula.Valid(S,A,R,arity,V,E,target,candidate)) ->
    Formula.Certified<S,A,R,arity,V,E,target>:
  Formula.Certified{candidate,valid}

# [impl->req~formalcd-formula-identity~1]
def describe(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
             -arity: @p: S -> Graph.Shape<A(p),R(p)>, -V: Data, -E: Data, -target: Graph.Shape<V,E>,
             formula: Formula.Certified<S,A,R,arity,V,E,target>) -> Formula.Code<S,A,R,V,E>:
  match formula:
    case Formula.Certified{code,valid}: code

# Certificate identity never participates in semantic equality.
def Same(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
         -arity: @p: S -> Graph.Shape<A(p),R(p)>, -V: Data, -E: Data, -target: Graph.Shape<V,E>,
         first: Formula.Certified<S,A,R,arity,V,E,target>, second: Formula.Certified<S,A,R,arity,V,E,target>) -> Type:
  Formula.Same(S,A,R,V,E,describe(S,A,R,arity,V,E,target,first),describe(S,A,R,arity,V,E,target,second))

# [proof->req~formalcd-metamodel-disciplines~1]
def admitted(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
             -arity: @p: S -> Graph.Shape<A(p),R(p)>, -V: Data, -E: Data, +target: Graph.Shape<V,E>,
             formula: Formula.Certified<S,A,R,arity,V,E,target>) ->
    Formula.Valid(S,A,R,arity,V,E,target,describe(S,A,R,arity,V,E,target,formula)):
  match formula:
    case Formula.Certified{code,valid}: valid

# [proof->req~formalcd-formula-identity~1]
def candidate_roundtrip(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
                        -arity: @p: S -> Graph.Shape<A(p),R(p)>, -V: Data, -E: Data, +target: Graph.Shape<V,E>,
                        +candidate: Formula.Code<S,A,R,V,E>, valid: Formula.Valid(S,A,R,arity,V,E,target,candidate)) ->
    Formula.Same(S,A,R,V,E,describe(S,A,R,arity,V,E,target,reconstruct(S,A,R,arity,V,E,target,candidate,valid)),candidate):
  Formula.refl(S,A,R,V,E,candidate)

# [proof->req~formalcd-formula-identity~1]
def formula_roundtrip(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
                      -arity: @p: S -> Graph.Shape<A(p),R(p)>, -V: Data, -E: Data, +target: Graph.Shape<V,E>,
                      formula: Formula.Certified<S,A,R,arity,V,E,target>) ->
    Same(S,A,R,arity,V,E,target,
      reconstruct(S,A,R,arity,V,E,target,describe(S,A,R,arity,V,E,target,formula),admitted(S,A,R,arity,V,E,target,formula)),formula):
  match formula:
    case Formula.Certified{code,valid}: Formula.refl(S,A,R,V,E,code)

# [proof->req~formalcd-formula-identity~1]
def identity_forward(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
                     -arity: @p: S -> Graph.Shape<A(p),R(p)>, -V: Data, -E: Data, +target: Graph.Shape<V,E>,
                     first: Formula.Certified<S,A,R,arity,V,E,target>, second: Formula.Certified<S,A,R,arity,V,E,target>,
                     same: Same(S,A,R,arity,V,E,target,first,second)) ->
    Formula.Same(S,A,R,V,E,describe(S,A,R,arity,V,E,target,first),describe(S,A,R,arity,V,E,target,second)):
  same

# [proof->req~formalcd-formula-identity~1]
def identity_backward(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
                      -arity: @p: S -> Graph.Shape<A(p),R(p)>, -V: Data, -E: Data, +target: Graph.Shape<V,E>,
                      first: Formula.Certified<S,A,R,arity,V,E,target>, second: Formula.Certified<S,A,R,arity,V,E,target>,
                      same: Formula.Same(S,A,R,V,E,describe(S,A,R,arity,V,E,target,first),describe(S,A,R,arity,V,E,target,second))) ->
    Same(S,A,R,arity,V,E,target,first,second):
  same

# [proof->req~formalcd-formula-identity~1]
def symbol(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
           +first: Formula.Code<S,A,R,V,E>, +second: Formula.Code<S,A,R,V,E>, same: Formula.Same(S,A,R,V,E,first,second)) ->
    {Formula.symbol(S,A,R,V,E,first) == Formula.symbol(S,A,R,V,E,second) : S}:
  match first second:
    case Formula.Formula{p,b} Formula.Formula{q,c}:
      match same:
        case (path,bindings): path
