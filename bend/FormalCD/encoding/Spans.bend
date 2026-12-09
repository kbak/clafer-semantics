import Base
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/span/Span.bend as Raw
import ../../DPGraph/admitted/Span.bend as Ends
import ../../DPGraph/support/Core.bend as Key
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow

# Canonical reification spans use each original link as its identity key.
# [impl->req~formalcd-metamodel-realization~1]
def original(-U: Data, +source: Vertex.Code<U>, +target: Vertex.Code<U>, -H: Data,
    span: Raw.Code<Vertex.Carrier(U,source),Vertex.Carrier(U,target),H>) -> Arrow.Code<U>:
  Arrow.Code{source,target,H,H,span,Fn.identity(H)}

def respect(-A: Data, -B: Data, -H: Data, +span: Raw.Code<A,B,H>, +x: H, +y: H, +same: {x == y : H}) ->
    Ends.Ends<A,B,H,H,span,span,x,y>:
  match span:
    case Raw.Code{Fn.Code{s},Fn.Code{t}}:
      Ends.Ends{Equal.cong(H,A,s,x,y,same),Equal.cong(H,B,t,x,y,same)}

# [proof->req~span-representation~1]
def original_valid(-U: Data, +source: Vertex.Code<U>, +target: Vertex.Code<U>, -H: Data,
    +span: Raw.Code<Vertex.Carrier(U,source),Vertex.Carrier(U,target),H>,
    source_valid: Vertex.Valid(U,source), target_valid: Vertex.Valid(U,target),
    live: Raw.Valid(Vertex.Carrier(U,source),Vertex.Carrier(U,target),H,span)) -> Arrow.Valid(U,original(U,source,target,H,span)):
  Arrow.admit(U,source,target,H,H,span,Fn.identity(H),source_valid,target_valid,
    (live,(Fn.realize_identity(H),x => y => same => respect(Vertex.Carrier(U,source),Vertex.Carrier(U,target),H,span,x,y,same))))

# [proof->req~span-representation~1]
def original_identity(-U: Data, +source: Vertex.Code<U>, +target: Vertex.Code<U>, -H: Data,
    +span: Raw.Code<Vertex.Carrier(U,source),Vertex.Carrier(U,target),H>, +x: H, +y: H,
    same: Key.Same(Arrow.Head(U,original(U,source,target,H,span)),Arrow.Identity(U,original(U,source,target,H,span)),
      Arrow.key(U,original(U,source,target,H,span)),Vertex.Box{x},Vertex.Box{y})) -> {x == y : H}:
  Equal.cong(Vertex.Box<H>,H,Vertex.unbox(H),Vertex.Box{x},Vertex.Box{y},same)

# Each source object contributes exactly one link to a canonical function span.
# [impl->req~formalcd-metamodel-realization~1]
def function(-U: Data, +source: Vertex.Code<U>, +target: Vertex.Code<U>,
    action: Fn.Code<Vertex.Carrier(U,source),Vertex.Carrier(U,target)>) -> Arrow.Code<U>:
  original(U,source,target,Vertex.Carrier(U,source),Raw.Code{Fn.identity(Vertex.Carrier(U,source)),action})

# [proof->req~span-representation~1]
def function_valid(-U: Data, +source: Vertex.Code<U>, +target: Vertex.Code<U>,
    +action: Fn.Code<Vertex.Carrier(U,source),Vertex.Carrier(U,target)>,
    source_valid: Vertex.Valid(U,source), target_valid: Vertex.Valid(U,target),
    live: Fn.Realizes(Vertex.Carrier(U,source),Vertex.Carrier(U,target),action)) -> Arrow.Valid(U,function(U,source,target,action)):
  original_valid(U,source,target,Vertex.Carrier(U,source),Raw.Code{Fn.identity(Vertex.Carrier(U,source)),action},
    source_valid,target_valid,(Fn.realize_identity(Vertex.Carrier(U,source)),live))
