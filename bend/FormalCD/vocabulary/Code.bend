import Base
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph

# B.4 Definitions 7–8, compatible vocabulary contract. The symbol inclusion and
# both arity actions are fixed descriptions, shared by all live certificates.
# [impl->req~formalcd-signature-extension~1]
type Code<-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -include: Builtin.Symbol -> S> is Data:
  Code{-project_vertices: @p: Builtin.Symbol -> A(include(p)) -> Arity.vertices(p),
       -project_edges: @p: Builtin.Symbol -> R(include(p)) -> Arity.edges(p),
       -lift_vertices: @p: Builtin.Symbol -> Arity.vertices(p) -> A(include(p)),
       -lift_edges: @p: Builtin.Symbol -> Arity.edges(p) -> R(include(p))}

def project(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -include: Builtin.Symbol -> S,
            code: Code<S,A,R,include>, -p: Builtin.Symbol) -> Graph.Code<A(include(p)),R(include(p)),Arity.vertices(p),Arity.edges(p)>:
  match code:
    case Code{pv,pe,lv,le}:
      Graph.Code{Fn.Code{x => pv(p,x)},Fn.Code{x => pe(p,x)}}

def lift(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -include: Builtin.Symbol -> S,
         code: Code<S,A,R,include>, -p: Builtin.Symbol) -> Graph.Code<Arity.vertices(p),Arity.edges(p),A(include(p)),R(include(p))>:
  match code:
    case Code{pv,pe,lv,le}:
      Graph.Code{Fn.Code{x => lv(p,x)},Fn.Code{x => le(p,x)}}

# Full dependent equality lifting: the returned source equation maps to the
# supplied target equation. Ordinary set-based injectivity supplies this exactly;
# no global uniqueness of native equality proofs is assumed.
def SymbolInjective(-S: Data, -include: Builtin.Symbol -> S) -> Type:
  @+p: Builtin.Symbol -> @+q: Builtin.Symbol -> @+given: {include(p) == include(q) : S} ->
    (&same: {p == q : Builtin.Symbol} ->
      {Equal.cong(Builtin.Symbol,S,include,p,q,same) == given : {include(p) == include(q) : S}})

def ArityAt(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
            -arity: @p: S -> Graph.Shape<A(p),R(p)>, -include: Builtin.Symbol -> S, -p: Builtin.Symbol) -> Type:
  &shape: Graph.Shape<A(include(p)),R(include(p))> ->
    ({shape == arity(include(p)) : Graph.Shape<A(include(p)),R(include(p))>} & Graph.ShapeValid(A(include(p)),R(include(p)),shape))

type At<-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
        -arity: @p: S -> Graph.Shape<A(p),R(p)>, -include: Builtin.Symbol -> S,
        -code: Code<S,A,R,include>, -p: Builtin.Symbol> is Type:
  At{shape: ArityAt(S,A,R,arity,include,p),
     project_valid: Graph.Valid(A(include(p)),R(include(p)),Arity.vertices(p),Arity.edges(p),arity(include(p)),Arity.shape(p),project(S,A,R,include,code,p)),
     lift_valid: Graph.Valid(Arity.vertices(p),Arity.edges(p),A(include(p)),R(include(p)),Arity.shape(p),arity(include(p)),lift(S,A,R,include,code,p)),
     lift_project: Graph.Same(Arity.vertices(p),Arity.edges(p),Arity.vertices(p),Arity.edges(p),
       Graph.compose(Arity.vertices(p),Arity.edges(p),A(include(p)),R(include(p)),Arity.vertices(p),Arity.edges(p),lift(S,A,R,include,code,p),project(S,A,R,include,code,p)),Graph.identity(Arity.vertices(p),Arity.edges(p))),
     project_lift: Graph.Same(A(include(p)),R(include(p)),A(include(p)),R(include(p)),
       Graph.compose(A(include(p)),R(include(p)),Arity.vertices(p),Arity.edges(p),A(include(p)),R(include(p)),project(S,A,R,include,code,p),lift(S,A,R,include,code,p)),Graph.identity(A(include(p)),R(include(p))))}

# Symbol realization is live, including in the bundled formula constructor.
# [impl->req~formalcd-signature-extension~1]
type Valid<-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
           -arity: @p: S -> Graph.Shape<A(p),R(p)>, -include: Builtin.Symbol -> S, -code: Code<S,A,R,include>> is Type:
  Valid{symbols: Fn.Realizes(Builtin.Symbol,S,Fn.Code{include}), injective: SymbolInjective(S,include),
        arities: @+p: Builtin.Symbol -> At<S,A,R,arity,include,code,p>}
