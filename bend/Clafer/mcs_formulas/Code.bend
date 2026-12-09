import Base
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../../FormalCD/vocabulary/FormulaEquality.bend as Equality

# SoSyM Figure 23 / Appendix 5: one owner and one complete formula per
# original identity. Neither total arguments nor the literal key is implicit.
# [impl->req~clafer-mcs-formulas~1]
type Code<-C: Data,-V: Data,-E: Data,-F: Data,-S: Data,-A: @s: S -> Data,-R: @s: S -> Data> is Data:
  Code{+owners: Fn.Code<F,C>,-formulas: F -> Formula.Code<S,A,R,V,E>}

def owners(-C: Data,-V: Data,-E: Data,-F: Data,-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,
    code: Code<C,V,E,F,S,A,R>) -> Fn.Code<F,C>:
  match code:
    case Code{owners,formulas}: owners

def formulas(-C: Data,-V: Data,-E: Data,-F: Data,-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,
    code: Code<C,V,E,F,S,A,R>) -> Fn.Code<F,Formula.Code<S,A,R,V,E>>:
  match code:
    case Code{owners,formulas}: Fn.Code{formulas}

# The full graph-binding condition precedes the independent bank disciplines.
def Bindings(-C: Data,-V: Data,-E: Data,-F: Data,-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,
    -arity: @s: S -> Graph.Shape<A(s),R(s)>,-shape: Graph.Shape<V,E>,+code: Code<C,V,E,F,S,A,R>) -> Type:
  match code:
    case Code{owners,formulas}: @+id: F -> Formula.Valid(S,A,R,arity,V,E,shape,formulas(id))

# Exact declaration image uses complete formula equality, including isolated
# arity vertices. An argument bag alone is not declaration membership.
# [impl->req~clafer-mcs-formulas~1]
def Member(-C: Data,-V: Data,-E: Data,-F: Data,-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,
    +code: Code<C,V,E,F,S,A,R>,p: S,binding: Graph.Code<A(p),R(p),V,E>) -> Type:
  match code:
    case Code{owners,formulas}: &id: F -> &f: Formula.Code<S,A,R,V,E> ->
      ({f == formulas(id) : Formula.Code<S,A,R,V,E>} & Formula.Same(S,A,R,V,E,f,Formula.Formula{p,binding}))

def presented(-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,-V: Data,-E: Data,
    +f: Formula.Code<S,A,R,V,E>) -> Formula.Same(S,A,R,V,E,f,
      Formula.Formula{Formula.symbol(S,A,R,V,E,f),Formula.binding(S,A,R,V,E,f)}):
  match f:
    case Formula.Formula{p,b}: Formula.refl(S,A,R,V,E,Formula.Formula{p,b})

# [proof->req~clafer-mcs-formulas~1]
def contains(-C: Data,-V: Data,-E: Data,-F: Data,-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,
    +code: Code<C,V,E,F,S,A,R>,+id: F,+f: Formula.Code<S,A,R,V,E>,
    observed: Fn.At(F,Formula.Code<S,A,R,V,E>,formulas(C,V,E,F,S,A,R,code),id,f)) ->
    Member(C,V,E,F,S,A,R,code,Formula.symbol(S,A,R,V,E,f),Formula.binding(S,A,R,V,E,f)):
  match code:
    case Code{owners,formulas}: (id,(f,(observed,presented(S,A,R,V,E,f))))

# [proof->req~clafer-mcs-formulas~1]
def respects(-C: Data,-V: Data,-E: Data,-F: Data,-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,
    +code: Code<C,V,E,F,S,A,R>,+p: S,+first: Graph.Code<A(p),R(p),V,E>,+second: Graph.Code<A(p),R(p),V,E>,
    same: Graph.Same(A(p),R(p),V,E,first,second),member: Member(C,V,E,F,S,A,R,code,p,first)) ->
    Member(C,V,E,F,S,A,R,code,p,second):
  match code:
    case Code{owners,formulas}:
      match member:
        case (id,(+f,(observed,original))):
          (id,(f,(observed,Equality.trans(S,A,R,V,E,f,Formula.Formula{p,first},Formula.Formula{p,second},original,({==},same)))))

# [impl->req~clafer-mcs-formulas~1]
def diagram(-C: Data,-V: Data,-E: Data,-F: Data,-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,
    +shape: Graph.Shape<V,E>,+code: Code<C,V,E,F,S,A,R>,endpoints: Graph.ShapeValid(V,E,shape)) -> Diagram.Object<S,A,R,V,E>:
  Diagram.Object{shape,endpoints,Member(C,V,E,F,S,A,R,code),respects(C,V,E,F,S,A,R,code)}
