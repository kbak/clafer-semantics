import Base
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/family/Dependent.bend as Dependent
import ../../DPGraph/span/Span.bend as Raw
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/isomorphism/Iso.bend as Iso
import ../../DPGraph/admitted/Span.bend as Ends
import ../../DPGraph/support/Core.bend as Key

# SoSyM Figure 21c / Table 3: source arguments retain every original occurrence.
# Native semantic identity is the fixed (formula, original arity arrow) key.
# It is independent of target evaluation and of any later isomorphism witness.
def point(-H: Data, x: H) -> Unit:
  Unit{}

def target(-F: Data, -E: Data, -I: @f: F -> Data, eval: @f: F -> I(f) -> E,
    +f: F, i: Vertex.Box<I(f)>) -> Vertex.Box<E>:
  Vertex.Box{eval(f,Vertex.unbox(I(f),i))}

# [impl->req~formalcd-realization-boundaries~1]
def span(-F: Data, -E: Data, -I: @f: F -> Data, -eval: @f: F -> I(f) -> E,
    +f: F) -> Raw.Code<Unit,Vertex.Box<E>,Vertex.Box<I(f)>>:
  Raw.Code{Fn.Code{point(Vertex.Box<I(f)>)},Fn.Code{target(F,E,I,eval,f)}}

def occurrence(-F: Data, -I: @f: F -> Data, +f: F, i: Vertex.Box<I(f)>) -> Vertex.Box<Dependent.Head<F,I>>:
  Vertex.Box{Dependent.Head{f,Vertex.unbox(I(f),i)}}

# [impl->req~span-representation~1]
def key(-F: Data, -I: @f: F -> Data, +f: F) -> Fn.Code<Vertex.Box<I(f)>,Vertex.Box<Dependent.Head<F,I>>>:
  Fn.Code{occurrence(F,I,f)}

# [impl->req~formalcd-realization-boundaries~1]
# [impl->req~predicate-key~1]
def SameArguments(-F: Data, -E: Data, -I: @f: F -> Data, -eval: @f: F -> I(f) -> E,
    +f: F, +g: F) -> Type:
  Iso.Iso<Unit,Vertex.Box<E>,Vertex.Box<I(f)>,Vertex.Box<I(g)>,Vertex.Box<Dependent.Head<F,I>>,Vertex.Box<Dependent.Head<F,I>>,
    span(F,E,I,eval,f),span(F,E,I,eval,g),key(F,I,f),key(F,I,g)>

# [proof->req~predicate-key~1]
def refl(-F: Data, -E: Data, -I: @f: F -> Data, -eval: @f: F -> I(f) -> E,
    +f: F) -> SameArguments(F,E,I,eval,f,f):
  Iso.refl(Unit,Vertex.Box<E>,Vertex.Box<I(f)>,Vertex.Box<Dependent.Head<F,I>>,span(F,E,I,eval,f),key(F,I,f))

# [proof->req~predicate-key~1]
def symm(-F: Data, -E: Data, -I: @f: F -> Data, -eval: @f: F -> I(f) -> E,
    +f: F, +g: F, same: SameArguments(F,E,I,eval,f,g)) -> SameArguments(F,E,I,eval,g,f):
  Iso.symm(Unit,Vertex.Box<E>,Vertex.Box<I(f)>,Vertex.Box<I(g)>,Vertex.Box<Dependent.Head<F,I>>,Vertex.Box<Dependent.Head<F,I>>,span(F,E,I,eval,f),span(F,E,I,eval,g),key(F,I,f),key(F,I,g),same)

# The fixed identity relation respects actual targets. Repeated target values
# are not used to identify different original occurrences.
# [proof->req~span-representation~1]
def respect(-F: Data, -E: Data, -I: @f: F -> Data, -eval: @f: F -> I(f) -> E,
    +f: F, +i: Vertex.Box<I(f)>, +j: Vertex.Box<I(f)>,
    same: Key.Same(Vertex.Box<I(f)>,Vertex.Box<Dependent.Head<F,I>>,key(F,I,f),i,j)) ->
    Ends.Ends<Unit,Vertex.Box<E>,Vertex.Box<I(f)>,Vertex.Box<I(f)>,span(F,E,I,eval,f),span(F,E,I,eval,f),i,j>:
  match i j:
    case Vertex.Box{x} Vertex.Box{y}:
      Ends.Ends{{==},Equal.cong(Vertex.Box<Dependent.Head<F,I>>,Vertex.Box<E>,h => Vertex.Box{Dependent.apply(F,E,I,eval,Vertex.unbox(Dependent.Head<F,I>,h))},occurrence(F,I,f,i),occurrence(F,I,f,j),same)}
