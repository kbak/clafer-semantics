import Base
import ../vocabulary/Formula.bend as Formula
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/span/Span.bend as Span
import ../../DPGraph/isomorphism/Iso.bend as Iso

# A formula's bag contains every original arity arrow, with its bound target.
def arrows(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
           c: Formula.Code<S,A,R,V,E>) -> Span.Code<Unit,E,R(Formula.symbol(S,A,R,V,E,c))>:
  match c:
    case Formula.Formula{p,Graph.Code{v,e}}:
      Span.Code{Fn.Code{i => Unit{}},e}

# [impl->req~formalcd-realization-boundaries~1]
def SameArguments(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
                  +f: Formula.Code<S,A,R,V,E>, +g: Formula.Code<S,A,R,V,E>) -> Type:
  Iso.Iso<Unit,E,R(Formula.symbol(S,A,R,V,E,f)),R(Formula.symbol(S,A,R,V,E,g)),
    R(Formula.symbol(S,A,R,V,E,f)),R(Formula.symbol(S,A,R,V,E,g)),
    arrows(S,A,R,V,E,f),arrows(S,A,R,V,E,g),
    Fn.identity(R(Formula.symbol(S,A,R,V,E,f))),Fn.identity(R(Formula.symbol(S,A,R,V,E,g)))>

# [impl->req~formalcd-realization-boundaries~1]
def Supported(-F: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
              -decode: F -> Formula.Code<S,A,R,V,E>) -> Type:
  @+f: F -> (&i: R(Formula.symbol(S,A,R,V,E,decode(f))) -> Unit)

# Admission and identity do not assume either support or separation.
# [impl->req~formalcd-realization-boundaries~1]
def Separated(-F: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
              -decode: F -> Formula.Code<S,A,R,V,E>) -> Type:
  @+f: F -> @+g: F ->
    {Formula.symbol(S,A,R,V,E,decode(f)) == Formula.symbol(S,A,R,V,E,decode(g)) : S} ->
    SameArguments(S,A,R,V,E,decode(f),decode(g)) -> {f == g : F}

# [proof->req~predicate-key~1]
def arguments_refl(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
                   +c: Formula.Code<S,A,R,V,E>) -> SameArguments(S,A,R,V,E,c,c):
  Iso.refl(Unit,E,R(Formula.symbol(S,A,R,V,E,c)),R(Formula.symbol(S,A,R,V,E,c)),
    arrows(S,A,R,V,E,c),Fn.identity(R(Formula.symbol(S,A,R,V,E,c))))

# [proof->req~predicate-key~1]
def arguments_symm(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
                   +f: Formula.Code<S,A,R,V,E>, +g: Formula.Code<S,A,R,V,E>,
                   same: SameArguments(S,A,R,V,E,f,g)) -> SameArguments(S,A,R,V,E,g,f):
  Iso.symm(Unit,E,R(Formula.symbol(S,A,R,V,E,f)),R(Formula.symbol(S,A,R,V,E,g)),
    R(Formula.symbol(S,A,R,V,E,f)),R(Formula.symbol(S,A,R,V,E,g)),
    arrows(S,A,R,V,E,f),arrows(S,A,R,V,E,g),
    Fn.identity(R(Formula.symbol(S,A,R,V,E,f))),Fn.identity(R(Formula.symbol(S,A,R,V,E,g))),same)
