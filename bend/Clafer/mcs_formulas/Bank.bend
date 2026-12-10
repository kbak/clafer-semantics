import Base
import ./Code.bend as Code
import ./Arguments.bend as Arguments
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram

# The typed function returns an actual full formula with fixed-description
# equality. This is execution evidence, separate from the two bank laws.
def At(-C: Data,-V: Data,-E: Data,-F: Data,-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,-arity: @s: S -> Graph.Shape<A(s),R(s)>,-shape: Graph.Shape<V,E>,+code: Code.Code<C,V,E,F,S,A,R>,+id: F) -> Type:
  &f: Formula.Code<S,A,R,V,E> -> (Fn.At(F,Formula.Code<S,A,R,V,E>,Code.formulas(C,V,E,F,S,A,R,code),id,f) & Formula.Valid(S,A,R,arity,V,E,shape,f))

# [impl->req~clafer-mcs-formulas~1]
def Admission(-C: Data,-V: Data,-E: Data,-F: Data,-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,-arity: @s: S -> Graph.Shape<A(s),R(s)>,-shape: Graph.Shape<V,E>,+code: Code.Code<C,V,E,F,S,A,R>) -> Type:
  @+id: F -> At(C,V,E,F,S,A,R,arity,shape,code,id)

def binding_observed(-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,-arity: @s: S -> Graph.Shape<A(s),R(s)>,-V: Data,-E: Data,-shape: Graph.Shape<V,E>,-expected: Formula.Code<S,A,R,V,E>,
    observed: &f: Formula.Code<S,A,R,V,E> -> ({f == expected : Formula.Code<S,A,R,V,E>} & Formula.Valid(S,A,R,arity,V,E,shape,f))) -> Formula.Valid(S,A,R,arity,V,E,shape,expected):
  match observed:
    case (f,(same,valid)):
      %same : Formula.Valid(S,A,R,arity,V,E,shape,_)
      valid

# [proof->req~clafer-mcs-formulas~1]
def bindings(-C: Data,-V: Data,-E: Data,-F: Data,-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,-arity: @s: S -> Graph.Shape<A(s),R(s)>,-shape: Graph.Shape<V,E>,+code: Code.Code<C,V,E,F,S,A,R>,admitted: Admission(C,V,E,F,S,A,R,arity,shape,code)) -> Code.Bindings(C,V,E,F,S,A,R,arity,shape,code):
  match code:
    case Code.Code{owners,formulas}: id => binding_observed(S,A,R,arity,V,E,shape,formulas(id),admitted(id))

def observe_at(-C: Data,-V: Data,-E: Data,-F: Data,-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,-arity: @s: S -> Graph.Shape<A(s),R(s)>,-shape: Graph.Shape<V,E>,+code: Code.Code<C,V,E,F,S,A,R>,+id: F,observed: At(C,V,E,F,S,A,R,arity,shape,code,id)) -> Fn.RealizationAt(F,Formula.Code<S,A,R,V,E>,Code.formulas(C,V,E,F,S,A,R,code),id):
  match code:
    case Code.Code{owners,formulas}:
      match observed:
        case (f,(same,valid)): (f,same)

# [proof->req~clafer-mcs-formulas~1]
def live(-C: Data,-V: Data,-E: Data,-F: Data,-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,-arity: @s: S -> Graph.Shape<A(s),R(s)>,-shape: Graph.Shape<V,E>,+code: Code.Code<C,V,E,F,S,A,R>,admitted: Admission(C,V,E,F,S,A,R,arity,shape,code)) -> Fn.Realizes(F,Formula.Code<S,A,R,V,E>,Code.formulas(C,V,E,F,S,A,R,code)):
  match code:
    case Code.Code{owners,formulas}: id => observe_at(C,V,E,F,S,A,R,arity,shape,Code.Code{owners,formulas},id,admitted(id))

# The opposite constructor consumes independent observations and validity
# queries of the very same fixed formula function.
def move_valid(-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,-arity: @s: S -> Graph.Shape<A(s),R(s)>,-V: Data,-E: Data,-shape: Graph.Shape<V,E>,-f: Formula.Code<S,A,R,V,E>,-g: Formula.Code<S,A,R,V,E>,same: {f == g : Formula.Code<S,A,R,V,E>},valid: Formula.Valid(S,A,R,arity,V,E,shape,f)) -> Formula.Valid(S,A,R,arity,V,E,shape,g):
  %same : Formula.Valid(S,A,R,arity,V,E,shape,_)
  valid

def admit_observed(-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,-arity: @s: S -> Graph.Shape<A(s),R(s)>,-V: Data,-E: Data,-shape: Graph.Shape<V,E>,-expected: Formula.Code<S,A,R,V,E>,
    valid: Formula.Valid(S,A,R,arity,V,E,shape,expected),observed: &f: Formula.Code<S,A,R,V,E> -> {f == expected : Formula.Code<S,A,R,V,E>}) ->
    &f: Formula.Code<S,A,R,V,E> -> ({f == expected : Formula.Code<S,A,R,V,E>} & Formula.Valid(S,A,R,arity,V,E,shape,f)):
  match observed:
    case (f,same):
      +same: {f == expected : Formula.Code<S,A,R,V,E>} = same
      (f,(same,move_valid(S,A,R,arity,V,E,shape,expected,f,Equal.sym(Formula.Code<S,A,R,V,E>,f,expected,same),valid)))

# [proof->req~clafer-mcs-formulas~1]
def admit(-C: Data,-V: Data,-E: Data,-F: Data,-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,-arity: @s: S -> Graph.Shape<A(s),R(s)>,-shape: Graph.Shape<V,E>,+code: Code.Code<C,V,E,F,S,A,R>,values: Fn.Realizes(F,Formula.Code<S,A,R,V,E>,Code.formulas(C,V,E,F,S,A,R,code)),valid: Code.Bindings(C,V,E,F,S,A,R,arity,shape,code)) -> Admission(C,V,E,F,S,A,R,arity,shape,code):
  match code:
    case Code.Code{owners,formulas}: id => admit_observed(S,A,R,arity,V,E,shape,formulas(id),valid(id),values(id))

# Actual declared membership keeps all vertices and original edge images.
# [proof->req~clafer-mcs-formulas~1]
def declared_at(-C: Data,-V: Data,-E: Data,-F: Data,-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,-arity: @s: S -> Graph.Shape<A(s),R(s)>,-shape: Graph.Shape<V,E>,+code: Code.Code<C,V,E,F,S,A,R>,+id: F,observed: At(C,V,E,F,S,A,R,arity,shape,code,id)) ->
    &f: Formula.Code<S,A,R,V,E> -> (Fn.At(F,Formula.Code<S,A,R,V,E>,Code.formulas(C,V,E,F,S,A,R,code),id,f) & Diagram.Declared(S,A,R,arity,V,E,shape,Code.Member(C,V,E,F,S,A,R,code),Formula.symbol(S,A,R,V,E,f),Formula.binding(S,A,R,V,E,f))):
  match code:
    case Code.Code{owners,formulas}:
      match observed:
        case (f,(same,valid)):
          +f: Formula.Code<S,A,R,V,E> = f
          +same: {f == formulas(id) : Formula.Code<S,A,R,V,E>} = same
          (f,(same,(valid,Code.contains(C,V,E,F,S,A,R,Code.Code{owners,formulas},id,f,same))))
