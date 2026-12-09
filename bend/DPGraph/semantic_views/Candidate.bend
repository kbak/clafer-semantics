import Base
import ./Span.bend as Span
import ./Arrow.bend as Arrow
import ./Realization.bend as Realization
import ./Observation.bend as Observation
import ../ambient/Arrow.bend as RawArrow
import ../span/Span.bend as Raw
import ../admitted/Span.bend as Ends
import ../support/Fixture.bend as Support
import ../semantic/Function.bend as Fn
import ../ambient/Vertex.bend as Vertex

# The mutation changes the target of each designated original Bool link.
# Both alternatives remain total; no admission or equality witness is assumed.
# [impl->req~span-representation~1]
def target(x: Bool) -> Bool:
  x

def ends(x: Bool) -> Span.Ends<Bool>:
  Span.Ends{False{},target(x)}

def view() -> Span.Code<Bool>:
  Span.Code{Bool,Fn.Code{ends}}

# [proof->req~span-representation~1]
def live() -> Span.Live(Bool,view()):
  x => (ends(Vertex.unbox(Bool,x)),{==})


def source_point() -> Vertex.Code<Bool>:
  Vertex.Code{Unit,Fn.Code{x => False{}}}

def source_valid() -> Vertex.Valid(Bool,source_point()):
  Vertex.valid(Unit,Bool,Fn.Code{x => False{}},(x => (False{},{==}),x => y => same => Support.unit_equal(x,y)))

def raw() -> RawArrow.Code<Bool>:
  RawArrow.Code{source_point(),Vertex.whole(Bool),Bool,Bool,
    Raw.Code{Fn.Code{x => Vertex.Box{Unit{}}},Fn.Code{x => Vertex.Box{target(x)}}},Fn.identity(Bool)}

def map() -> Fn.Code<RawArrow.Head(Bool,raw()),Span.Head(Bool,view())>:
  Fn.identity(Vertex.Box<Bool>)

def arrow() -> Arrow.Code<Bool>:
  Arrow.Code{raw(),view(),map()}

# The mutant preserves complete raw admission and exact support realization.
# [proof->req~setmap-semantic-graph~1]
def admitted() -> Arrow.Valid(Bool,arrow()):
  (RawArrow.admit(Bool,source_point(),Vertex.whole(Bool),Bool,Bool,
    Raw.Code{Fn.Code{x => Vertex.Box{Unit{}}},Fn.Code{x => Vertex.Box{target(x)}}},Fn.identity(Bool),source_valid(),Vertex.whole_valid(Bool),
    ((x => (Vertex.Box{Unit{}},{==}),x => (Vertex.Box{target(x)},{==})),(x => (x,{==}),x => y => same => Ends.Ends{{==},Equal.cong(Bool,Vertex.Box<Bool>,x => Vertex.Box{target(x)},x,y,same)}))),
   Realization.Valid{x => (x,{==}),h => (h,{==}),
    x => y => same => Vertex.box_equal(Bool,x,y,Equal.cong(Vertex.Box<Bool>,Bool,Vertex.unbox(Bool),Vertex.Box{Vertex.unbox(Bool,x)},Vertex.Box{Vertex.unbox(Bool,y)},same)),
    x => y => same => Equal.cong(Vertex.Box<Bool>,Vertex.Box<Bool>,h => Vertex.Box{Vertex.unbox(Bool,h)},x,y,same),x => {==}})

def observe(+x: Bool) -> Bool:
  Span.target(Bool,Fn.observe(Span.Head(Bool,Arrow.span(Bool,arrow())),Span.Ends<Bool>,Span.endpoints(Bool,Arrow.span(Bool,arrow())),Vertex.Box{x},Observation.live(Bool,arrow(),admitted())))
