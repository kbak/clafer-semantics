import Base
import ./Support.bend as Support
import ./Source.bend as Source
import ./Arguments.bend as Arguments
import ./Predicate.bend as Predicate
import ./KeyPacket.bend as KeyPacket
import ../canonical_arities/Packet.bend as Canonical
import ../canonical_arities/Structural.bend as Structural
import ../canonical_arities/Fiber.bend as Fiber
import ../disciplines/ArityPacket.bend as Packet
import ../realization/Arguments.bend as Exact
import ../realization/Conditions.bend as Conditions
import ../vocabulary/Formula.bend as Formula
import ../reification/Tags.bend as Tags
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/family/Dependent.bend as Dependent
import ../../DPGraph/predicates/Unary.bend as Unary
import ../../DPGraph/isomorphism/Iso.bend as Iso
import ../../DPGraph/admitted/Span.bend as Ends
import ../../DPGraph/interpretation/Dispatch.bend as Dispatch
import ../../DPGraph/signature/Index.bend as Index

# SoSyM Figure 21c: full formulas include isolated vertex assignments.
type Node is Data:
  Start{}
  Finish{}
  Isolated{}

type Symbol is Data:
  Repeated{}
  ZeroArity{}

type Edge is Data:
  Edge{+source: Bool,+target: Bool,+parallel: Bool}

def edge_source(e: Edge) -> Bool:
  match e:
    case Edge{s,t,i}: s

def edge_target(e: Edge) -> Bool:
  match e:
    case Edge{s,t,i}: t

def shape() -> Graph.Shape<Bool,Edge>:
  Graph.Shape{Fn.Code{edge_source},Fn.Code{edge_target}}

def vertices(s: Symbol) -> Data:
  match s:
    case Repeated{}: Node
    case ZeroArity{}: Unit

def edges(s: Symbol) -> Data:
  match s:
    case Repeated{}: Bool
    case ZeroArity{}: Empty

def arity(s: Symbol) -> Graph.Shape<vertices(s),edges(s)>:
  match s:
    case Repeated{}: Graph.Shape{Fn.Code{i => Start{}},Fn.Code{i => Finish{}}}
    case ZeroArity{}: Graph.Shape{Fn.Code{Logic.absurd(Unit)},Fn.Code{Logic.absurd(Unit)}}

def vertex_image(f: Bool,n: Node) -> Bool:
  match n:
    case Start{}: False{}
    case Finish{}: False{}
    case Isolated{}: f

def repeated_edge(i: Bool) -> Edge:
  Edge{False{},False{},False{}}

# [impl->req~formalcd-formula-identity~1]
def full(f: Bool) -> Formula.Code<Symbol,vertices,edges,Bool,Edge>:
  Formula.Formula{Repeated{},Graph.Code{Fn.Code{vertex_image(f)},Fn.Code{repeated_edge}}}

def full_valid(+f: Bool) -> Formula.Valid(Symbol,vertices,edges,arity,Bool,Edge,shape(),full(f)):
  (n => (vertex_image(f,n),{==}),i => (repeated_edge(i),({==},({==},{==}))))

def zero() -> Formula.Code<Symbol,vertices,edges,Bool,Edge>:
  Formula.Formula{ZeroArity{},Graph.Code{Fn.Code{u => False{}},Fn.Code{Logic.absurd(Edge)}}}

def zero_edge(+i: Empty) -> Graph.EdgeAt(Unit,Empty,Bool,Edge,arity(ZeroArity{}),shape(),Graph.Code{Fn.Code{u => False{}},Fn.Code{Logic.absurd(Edge)}},i):
  match i:

def zero_valid() -> Formula.Valid(Symbol,vertices,edges,arity,Bool,Edge,shape(),zero()):
  (u => (False{},{==}),zero_edge)

def empty_decode(f: Empty) -> Formula.Code<Symbol,vertices,edges,Bool,Edge>:
  match f:

def empty_evaluate(f: Empty,i: edges(Formula.symbol(Symbol,vertices,edges,Bool,Edge,empty_decode(f)))) -> Edge:
  match f:

def zero_decode(f: Unit) -> Formula.Code<Symbol,vertices,edges,Bool,Edge>:
  zero()

def zero_evaluate(f: Unit,i: Empty) -> Edge:
  match i:

def positive_decode(f: Unit) -> Formula.Code<Symbol,vertices,edges,Bool,Edge>:
  full(True{})

def positive_evaluate(f: Unit,i: Bool) -> Edge:
  repeated_edge(i)

def collision_decode(f: Bool) -> Formula.Code<Symbol,vertices,edges,Bool,Edge>:
  full(f)

def collision_evaluate(f: Bool,i: Bool) -> Edge:
  repeated_edge(i)

def mixed_decode(f: Bool) -> Formula.Code<Symbol,vertices,edges,Bool,Edge>:
  match f:
    case False{}: zero()
    case True{}: full(True{})

def mixed_evaluate(f: Bool,i: edges(Formula.symbol(Symbol,vertices,edges,Bool,Edge,mixed_decode(f)))) -> Edge:
  match f:
    case False{}: zero_evaluate(Unit{},i)
    case True{}: repeated_edge(i)

def ambient(F: Data) -> Data:
  Tags.Object<Bool,Edge,F,Symbol>

def packet(-F: Data,-decode: F -> Formula.Code<Symbol,vertices,edges,Bool,Edge>,
    -eval: @f: F -> edges(Formula.symbol(Symbol,vertices,edges,Bool,Edge,decode(f))) -> Edge) -> Packet.Code<ambient(F)>:
  Canonical.packet(Bool,Edge,F,Symbol,vertices,edges,shape(),decode,eval)

def empty_packet() -> Packet.Code<ambient(Empty)>:
  packet(Empty,empty_decode,empty_evaluate)

def zero_packet() -> Packet.Code<ambient(Unit)>:
  packet(Unit,zero_decode,zero_evaluate)

def positive_packet() -> Packet.Code<ambient(Unit)>:
  packet(Unit,positive_decode,positive_evaluate)

def collision_packet() -> Packet.Code<ambient(Bool)>:
  packet(Bool,collision_decode,collision_evaluate)

def mixed_packet() -> Packet.Code<ambient(Bool)>:
  packet(Bool,mixed_decode,mixed_evaluate)

def endpoint_live() -> Graph.ShapeValid(Bool,Edge,shape()):
  (e => (edge_source(e),{==}),e => (edge_target(e),{==}))

def admit(-F: Data,-decode: F -> Formula.Code<Symbol,vertices,edges,Bool,Edge>,
    -eval: @f: F -> edges(Formula.symbol(Symbol,vertices,edges,Bool,Edge,decode(f))) -> Edge,
    live: Fn.Realizes(F,Formula.Code<Symbol,vertices,edges,Bool,Edge>,Fn.Code{decode}),exact: Exact.Exact<F,Symbol,vertices,edges,Bool,Edge,decode,eval>) -> Packet.Admitted(ambient(F),packet(F,decode,eval)):
  Structural.admitted(Bool,Edge,F,Symbol,vertices,edges,shape(),decode,eval,endpoint_live(),live,exact)

def positive_arguments() -> Exact.Exact<Unit,Symbol,vertices,edges,Bool,Edge,positive_decode,positive_evaluate>:
  Exact.Exact{f => i => (repeated_edge(i),{==}),f => i => {==}}

def collision_arguments() -> Exact.Exact<Bool,Symbol,vertices,edges,Bool,Edge,collision_decode,collision_evaluate>:
  Exact.Exact{f => i => (repeated_edge(i),{==}),f => i => {==}}

# [proof->req~formalcd-metamodel-realization~1]
def positive_admitted() -> Packet.Admitted(ambient(Unit),positive_packet()):
  admit(Unit,positive_decode,positive_evaluate,f => (positive_decode(f),{==}),positive_arguments())

# [proof->req~formalcd-metamodel-realization~1]
def collision_admitted() -> Packet.Admitted(ambient(Bool),collision_packet()):
  admit(Bool,collision_decode,collision_evaluate,f => (collision_decode(f),{==}),collision_arguments())

def ArgsTotal(-F: Data,+p: Packet.Code<ambient(F)>) -> Type:
  Unary.Total(Packet.Formulas(ambient(F),p),Packet.Maps(ambient(F),p),Packet.args_Head(ambient(F),p),Packet.args_span(ambient(F),p))

def LiteralKey(-F: Data,+p: Packet.Code<ambient(F)>) -> Type:
  Dispatch.key(ambient(F),2n,KeyPacket.packet(ambient(F),p))

# [proof->req~formalcd-realization-boundaries~1]
def empty_total() -> ArgsTotal(Empty,empty_packet()):
  Support.empty_total(Bool,Edge,Symbol,vertices,edges,shape(),empty_decode,empty_evaluate)

def impossible_box(x: Vertex.Box<Empty>) -> Empty:
  Vertex.unbox(Empty,x)

def empty_key_at(+x: Vertex.Box<Empty>,+y: Vertex.Box<Empty>) -> {x == y : Vertex.Box<Empty>}:
  match x:
    case Vertex.Box{none}:
      match none:

# [proof->req~formalcd-realization-boundaries~1]
def empty_key() -> LiteralKey(Empty,empty_packet()):
  x => y => bags => empty_key_at(x,y)

# [proof->req~formalcd-realization-boundaries~1]
def zero_not_total(total: ArgsTotal(Unit,zero_packet())) -> Empty:
  Support.empty_arity_refutes_total(Bool,Edge,Unit,Symbol,vertices,edges,shape(),zero_decode,zero_evaluate,Unit{},Logic.absurd(Empty),total)

# The vocabulary includes Zero, but the effective positive bank contains only
# the repeated formula. Support does not quantify over unused symbols.
# [proof->req~formalcd-realization-boundaries~1]
def positive_total() -> ArgsTotal(Unit,positive_packet()):
  Support.total_of_supported(Bool,Edge,Unit,Symbol,vertices,edges,shape(),positive_decode,positive_evaluate,f => (False{},Unit{}))

def unit_boxes(+x: Vertex.Box<Unit>,+y: Vertex.Box<Unit>) -> {x == y : Vertex.Box<Unit>}:
  match x y:
    case Vertex.Box{Unit{}} Vertex.Box{Unit{}}: {==}

# [proof->req~formalcd-realization-boundaries~1]
def positive_key() -> LiteralKey(Unit,positive_packet()):
  x => y => bags => unit_boxes(x,y)

def collision_indices(f: Bool) -> Data:
  Bool

def position(h: Vertex.Box<Dependent.Head<Bool,collision_indices>>) -> Bool:
  match h:
    case Vertex.Box{Dependent.Head{f,i}}: i

def arguments_relation() -> Iso.Code<Vertex.Box<Bool>,Vertex.Box<Bool>>:
  Iso.Code{x => y => {x == y : Vertex.Box<Bool>}}

def arguments_related(+f: Bool,+g: Bool,+x: Vertex.Box<Bool>,+y: Vertex.Box<Bool>,same: {x == y : Vertex.Box<Bool>}) ->
    Iso.Rel<Unit,Vertex.Box<Edge>,Vertex.Box<Bool>,Vertex.Box<Bool>,Source.span(Bool,Edge,collision_indices,collision_evaluate,f),Source.span(Bool,Edge,collision_indices,collision_evaluate,g),arguments_relation(),x,y>:
  Iso.Rel{Iso.Witness{same},Ends.Ends{{==},{==}}}

def arguments_equal(-f: Bool,-g: Bool,-x: Vertex.Box<Bool>,-y: Vertex.Box<Bool>,related: Iso.Rel<Unit,Vertex.Box<Edge>,Vertex.Box<Bool>,Vertex.Box<Bool>,Source.span(Bool,Edge,collision_indices,collision_evaluate,f),Source.span(Bool,Edge,collision_indices,collision_evaluate,g),arguments_relation(),x,y>) -> {x == y : Vertex.Box<Bool>}:
  match related:
    case Iso.Rel{Iso.Witness{same},ends}: same

def occurrence_same(+f: Bool,+g: Bool,+x: Vertex.Box<Bool>,+y: Vertex.Box<Bool>,
    same: {Source.occurrence(Bool,collision_indices,f,x) == Source.occurrence(Bool,collision_indices,f,y) : Vertex.Box<Dependent.Head<Bool,collision_indices>>}) ->
    {Source.occurrence(Bool,collision_indices,g,x) == Source.occurrence(Bool,collision_indices,g,y) : Vertex.Box<Dependent.Head<Bool,collision_indices>>}:
  Equal.cong(Bool,Vertex.Box<Dependent.Head<Bool,collision_indices>>,i => Vertex.Box{Dependent.Head{g,i}},Vertex.unbox(Bool,x),Vertex.unbox(Bool,y),
    Equal.cong(Vertex.Box<Dependent.Head<Bool,collision_indices>>,Bool,position,Source.occurrence(Bool,collision_indices,f,x),Source.occurrence(Bool,collision_indices,f,y),same))

def arguments_out(+f: Bool,+g: Bool,+x: Vertex.Box<Bool>,+x2: Vertex.Box<Bool>,+y: Vertex.Box<Bool>,+y2: Vertex.Box<Bool>,
    same: {Source.occurrence(Bool,collision_indices,f,x) == Source.occurrence(Bool,collision_indices,f,x2) : Vertex.Box<Dependent.Head<Bool,collision_indices>>},
    first: Iso.Rel<Unit,Vertex.Box<Edge>,Vertex.Box<Bool>,Vertex.Box<Bool>,Source.span(Bool,Edge,collision_indices,collision_evaluate,f),Source.span(Bool,Edge,collision_indices,collision_evaluate,g),arguments_relation(),x,y>,
    second: Iso.Rel<Unit,Vertex.Box<Edge>,Vertex.Box<Bool>,Vertex.Box<Bool>,Source.span(Bool,Edge,collision_indices,collision_evaluate,f),Source.span(Bool,Edge,collision_indices,collision_evaluate,g),arguments_relation(),x2,y2>) ->
    {Source.occurrence(Bool,collision_indices,g,y) == Source.occurrence(Bool,collision_indices,g,y2) : Vertex.Box<Dependent.Head<Bool,collision_indices>>}:
  Equal.trans(Vertex.Box<Dependent.Head<Bool,collision_indices>>,Source.occurrence(Bool,collision_indices,g,y),Source.occurrence(Bool,collision_indices,g,x),Source.occurrence(Bool,collision_indices,g,y2),
    Equal.cong(Vertex.Box<Bool>,Vertex.Box<Dependent.Head<Bool,collision_indices>>,Source.occurrence(Bool,collision_indices,g),y,x,Equal.sym(Vertex.Box<Bool>,x,y,arguments_equal(f,g,x,y,first))),
    Equal.trans(Vertex.Box<Dependent.Head<Bool,collision_indices>>,Source.occurrence(Bool,collision_indices,g,x),Source.occurrence(Bool,collision_indices,g,x2),Source.occurrence(Bool,collision_indices,g,y2),occurrence_same(f,g,x,x2,same),
      Equal.cong(Vertex.Box<Bool>,Vertex.Box<Dependent.Head<Bool,collision_indices>>,Source.occurrence(Bool,collision_indices,g),x2,y2,arguments_equal(f,g,x2,y2,second))))

def arguments_into(+f: Bool,+g: Bool,+x: Vertex.Box<Bool>,+x2: Vertex.Box<Bool>,+y: Vertex.Box<Bool>,+y2: Vertex.Box<Bool>,
    same: {Source.occurrence(Bool,collision_indices,g,y) == Source.occurrence(Bool,collision_indices,g,y2) : Vertex.Box<Dependent.Head<Bool,collision_indices>>},
    first: Iso.Rel<Unit,Vertex.Box<Edge>,Vertex.Box<Bool>,Vertex.Box<Bool>,Source.span(Bool,Edge,collision_indices,collision_evaluate,f),Source.span(Bool,Edge,collision_indices,collision_evaluate,g),arguments_relation(),x,y>,
    second: Iso.Rel<Unit,Vertex.Box<Edge>,Vertex.Box<Bool>,Vertex.Box<Bool>,Source.span(Bool,Edge,collision_indices,collision_evaluate,f),Source.span(Bool,Edge,collision_indices,collision_evaluate,g),arguments_relation(),x2,y2>) ->
    {Source.occurrence(Bool,collision_indices,f,x) == Source.occurrence(Bool,collision_indices,f,x2) : Vertex.Box<Dependent.Head<Bool,collision_indices>>}:
  arguments_out(g,f,y,y2,x,x2,same,
    arguments_related(g,f,y,x,Equal.sym(Vertex.Box<Bool>,x,y,arguments_equal(f,g,x,y,first))),
    arguments_related(g,f,y2,x2,Equal.sym(Vertex.Box<Bool>,x2,y2,arguments_equal(f,g,x2,y2,second))))

# The bijection retains both original occurrences although their targets agree.
# [proof->req~formalcd-realization-boundaries~1]
def collision_arguments_same(+f: Bool,+g: Bool) -> Source.SameArguments(Bool,Edge,collision_indices,collision_evaluate,f,g):
  Iso.Iso{arguments_relation(),
    x => y => (x,(y,(arguments_related(f,g,x,x,{==}),arguments_related(f,g,y,y,{==})))),
    x => y => (x,(y,(arguments_related(f,g,x,x,{==}),arguments_related(f,g,y,y,{==})))),
    x => x2 => y => y2 => same => first => second => arguments_out(f,g,x,x2,y,y2,same,first,second),
    x => x2 => y => y2 => same => first => second => arguments_into(f,g,x,x2,y,y2,same,first,second)}

# [proof->req~formalcd-realization-boundaries~1]
def collision_not_key(key: LiteralKey(Bool,collision_packet())) -> Empty:
  Logic.false_true(Equal.cong(Vertex.Box<Bool>,Bool,Vertex.unbox(Bool),Vertex.Box{False{}},Vertex.Box{True{}},
    KeyPacket.to_pair(ambient(Bool),collision_packet(),key)(Vertex.Box{False{}},Vertex.Box{True{}},
      Arguments.to_packet(Bool,Edge,Bool,Symbol,vertices,edges,shape(),collision_decode,collision_evaluate,False{},True{},collision_arguments_same(False{},True{})),
      Predicate.of_symbol(Bool,Edge,Bool,Symbol,vertices,edges,shape(),collision_decode,collision_evaluate,Vertex.Box{False{}},Vertex.Box{True{}},{==}))))

# [proof->req~formalcd-realization-boundaries~1]
def same_symbol_bags() -> Predicate.Bags(Bool,Edge,Bool,Symbol,vertices,edges,shape(),collision_decode,collision_evaluate,Vertex.Box{False{}},Vertex.Box{True{}}):
  Predicate.of_symbol(Bool,Edge,Bool,Symbol,vertices,edges,shape(),collision_decode,collision_evaluate,Vertex.Box{False{}},Vertex.Box{True{}},{==})

def symbol_flag(s: Symbol) -> Bool:
  match s:
    case Repeated{}: True{}
    case ZeroArity{}: False{}

# [proof->req~formalcd-realization-boundaries~1]
def distinct_symbols_rejected(bags: Predicate.Bags(Bool,Edge,Bool,Symbol,vertices,edges,shape(),mixed_decode,mixed_evaluate,Vertex.Box{False{}},Vertex.Box{True{}})) -> Empty:
  Logic.false_true(Equal.cong(Symbol,Bool,symbol_flag,ZeroArity{},Repeated{},
    Predicate.to_symbol(Bool,Edge,Bool,Symbol,vertices,edges,shape(),mixed_decode,mixed_evaluate,Vertex.Box{False{}},Vertex.Box{True{}},bags)))

# Runtime observations use the same admitted full formula and original links.
def isolated_read(+f: Bool,valid: Formula.Valid(Symbol,vertices,edges,arity,Bool,Edge,shape(),full(f))) -> Bool:
  match valid:
    case (vs,es): Fn.observe(Node,Bool,Fn.Code{vertex_image(f)},Isolated{},vs)

def isolated_image(+f: Bool) -> Bool:
  isolated_read(f,full_valid(f))

# [proof->req~formalcd-formula-identity~1]
def isolated_exact(+f: Bool) -> {isolated_image(f) == f : Bool}:
  {==}

def original_link(+f: Bool,+i: Bool) -> Vertex.Box<Dependent.Head<Bool,collision_indices>>:
  Fiber.head(Bool,Edge,collision_indices,collision_evaluate,Vertex.Box{f},Fiber.backward(Bool,Edge,collision_indices,collision_evaluate,Vertex.Box{f},Vertex.Box{i}))

def original_links(+f: Bool) -> List<&2,Vertex.Box<Dependent.Head<Bool,collision_indices>>>:
  [original_link(f,False{}),original_link(f,True{})]

def target_of(h: Vertex.Box<Dependent.Head<Bool,collision_indices>>) -> Vertex.Box<Edge>:
  Vertex.Box{Dependent.apply(Bool,Edge,collision_indices,collision_evaluate,Vertex.unbox(Dependent.Head<Bool,collision_indices>,h))}

def argument_values(+f: Bool) -> List<&2,Vertex.Box<Edge>>:
  [target_of(original_link(f,False{})),target_of(original_link(f,True{}))]

def count(-T: Data,xs: List<&2,T>) -> Nat:
  match xs:
    case []: 0n
    case x <> rest: 1n+count(T,rest)

# [proof->req~span-representation~1]
def original_count(+f: Bool) -> {count(Vertex.Box<Dependent.Head<Bool,collision_indices>>,original_links(f)) == 2n : Nat}:
  {==}

# [proof->req~span-representation~1]
def distinct_occurrences(+f: Bool,same: {original_link(f,False{}) == original_link(f,True{}) : Vertex.Box<Dependent.Head<Bool,collision_indices>>}) -> Empty:
  Logic.false_true(Equal.cong(Vertex.Box<Dependent.Head<Bool,collision_indices>>,Bool,position,original_link(f,False{}),original_link(f,True{}),same))

def bool_eq(a: Bool,b: Bool) -> Bool:
  match a b:
    case False{} False{}: True{}
    case False{} True{}: False{}
    case True{} False{}: False{}
    case True{} True{}: True{}

def edge_eq(a: Vertex.Box<Edge>,b: Vertex.Box<Edge>) -> Bool:
  match a b:
    case Vertex.Box{Edge{sa,ta,ia}} Vertex.Box{Edge{sb,tb,ib}}:
      Bool.and(bool_eq(sa,sb),Bool.and(bool_eq(ta,tb),bool_eq(ia,ib)))

# The two-order comparison is the complete bag comparison for this fixed
# two-occurrence family. Equal targets do not remove either occurrence.
def bag_pair(+a: List<&2,Vertex.Box<Edge>>,+b: List<&2,Vertex.Box<Edge>>) -> Bool:
  match a:
    case x <> y <> []:
      match b:
        case u <> v <> []: Bool.or(Bool.and(edge_eq(x,u),edge_eq(y,v)),Bool.and(edge_eq(x,v),edge_eq(y,u)))
        case _: False{}
    case _: False{}

def same_bags(+a: Bool,+b: Bool) -> Bool:
  bag_pair(argument_values(a),argument_values(b))

# [proof->req~predicate-key~1]
def same_bags_true(+a: Bool,+b: Bool) -> {same_bags(a,b) == True{} : Bool}:
  {==}

# The immutable proof helper mentions the complete binding comparison itself,
# not Candidate.full_identity, so the candidate remains well typed when mutated.
# [proof->req~formalcd-formula-identity~1]
def identity_sound(+a: Bool,+b: Bool,accepted: {bool_eq(isolated_image(a),isolated_image(b)) == True{} : Bool}) ->
    Formula.Same(Symbol,vertices,edges,Bool,Edge,full(a),full(b)):
  match a b:
    case False{} False{}: Formula.refl(Symbol,vertices,edges,Bool,Edge,full(False{}))
    case False{} True{}: Logic.absurd(Formula.Same(Symbol,vertices,edges,Bool,Edge,full(False{}),full(True{})),Logic.false_true(accepted))
    case True{} False{}: Logic.absurd(Formula.Same(Symbol,vertices,edges,Bool,Edge,full(True{}),full(False{})),Logic.false_true(accepted))
    case True{} True{}: Formula.refl(Symbol,vertices,edges,Bool,Edge,full(True{}))

# A checked status carries its actual semantic proof or refutation.
type Status<-T: Type> is Type:
  Accepted{proof: T}
  Rejected{refute: T -> Empty}

def report(-T: Type,status: Status<T>) -> Bool:
  match status:
    case Accepted{proof}: True{}
    case Rejected{refute}: False{}

def empty_status() -> Bool:
  report(ArgsTotal(Empty,empty_packet()) & LiteralKey(Empty,empty_packet()),Accepted{(empty_total(),empty_key())})

def zero_status() -> Bool:
  report(ArgsTotal(Unit,zero_packet()),Rejected{zero_not_total})

def positive_total_status() -> Bool:
  report(ArgsTotal(Unit,positive_packet()),Accepted{positive_total()})

def same_symbol_status() -> Bool:
  report(Predicate.Bags(Bool,Edge,Bool,Symbol,vertices,edges,shape(),collision_decode,collision_evaluate,Vertex.Box{False{}},Vertex.Box{True{}}),Accepted{same_symbol_bags()})

def distinct_symbol_status() -> Bool:
  report(Predicate.Bags(Bool,Edge,Bool,Symbol,vertices,edges,shape(),mixed_decode,mixed_evaluate,Vertex.Box{False{}},Vertex.Box{True{}}),Rejected{distinct_symbols_rejected})

# An observer respects the transported whole binding, including symbol paths.
# It never assumes uniqueness of those paths.
def isolated_code(p: Symbol,b: Graph.Code<vertices(p),edges(p),Bool,Edge>) -> Fn.Code<Unit,Bool>:
  match p:
    case Repeated{}:
      match b:
        case Graph.Code{Fn.Code{vs},es}: Fn.Code{u => vs(Isolated{})}
    case ZeroArity{}: Fn.Code{u => False{}}

def observe_formula(c: Formula.Code<Symbol,vertices,edges,Bool,Edge>) -> Fn.Code<Unit,Bool>:
  match c:
    case Formula.Formula{p,b}: isolated_code(p,b)

def isolated_maps(+p: Symbol,+b: Graph.Code<vertices(p),edges(p),Bool,Edge>,+c: Graph.Code<vertices(p),edges(p),Bool,Edge>,
    same: Graph.Same(vertices(p),edges(p),Bool,Edge,b,c)) -> Fn.Same(Unit,Bool,isolated_code(p,b),isolated_code(p,c)):
  match p:
    case Repeated{}:
      match b c:
        case Graph.Code{Fn.Code{bv},be} Graph.Code{Fn.Code{cv},ce}:
          match same:
            case (vs,es): u => vs(Isolated{})
    case ZeroArity{}: u => {==}

def isolated_path(+p: Symbol,+q: Symbol,+eq: {p == q : Symbol},+b: Graph.Code<vertices(p),edges(p),Bool,Edge>) ->
    @+c: Graph.Code<vertices(q),edges(q),Bool,Edge> ->
      Graph.Same(vertices(q),edges(q),Bool,Edge,Formula.cast(Symbol,vertices,edges,Bool,Edge,p,q,eq,b),c) ->
      Fn.Same(Unit,Bool,isolated_code(p,b),isolated_code(q,c)):
  %h@eq : @+c: Graph.Code<vertices(_),edges(_),Bool,Edge> ->
      Graph.Same(vertices(_),edges(_),Bool,Edge,Formula.cast(Symbol,vertices,edges,Bool,Edge,p,_,h,b),c) ->
      Fn.Same(Unit,Bool,isolated_code(p,b),isolated_code(_,c))
  c => same => isolated_maps(p,b,c,same)

def observe_same(+f: Formula.Code<Symbol,vertices,edges,Bool,Edge>,+g: Formula.Code<Symbol,vertices,edges,Bool,Edge>,
    same: Formula.Same(Symbol,vertices,edges,Bool,Edge,f,g)) -> Fn.Same(Unit,Bool,observe_formula(f),observe_formula(g)):
  match f g:
    case Formula.Formula{p,b} Formula.Formula{q,c}:
      match same:
        case (path,maps): isolated_path(p,q,path,b,c,maps)

# The Bool carrier has exactly the two full formulas, not duplicate presentations
# of a single formula. This is essential to the literal-key counterexample.
# [proof->req~formalcd-formula-identity~1]
def full_injective(+a: Bool,+b: Bool,same: Formula.Same(Symbol,vertices,edges,Bool,Edge,full(a),full(b))) -> {a == b : Bool}:
  observe_same(full(a),full(b),same)(Unit{})

# [proof->req~formalcd-formula-identity~1]
def full_distinct(same: Formula.Same(Symbol,vertices,edges,Bool,Edge,full(False{}),full(True{}))) -> Empty:
  Logic.false_true(full_injective(False{},True{},same))

def bool_refl(+a: Bool) -> {bool_eq(a,a) == True{} : Bool}:
  match a:
    case False{}: {==}
    case True{}: {==}

# [proof->req~formalcd-formula-identity~1]
def identity_complete(+a: Bool,+b: Bool,same: Formula.Same(Symbol,vertices,edges,Bool,Edge,full(a),full(b))) ->
    {bool_eq(isolated_image(a),isolated_image(b)) == True{} : Bool}:
  +eq: {a == b : Bool} = full_injective(a,b,same)
  %eq : {bool_eq(isolated_image(a),isolated_image(_)) == True{} : Bool}
  bool_refl(a)

# The bag test is exact for the entire two-occurrence source family.
# [proof->req~predicate-key~1]
def same_bags_sound(+a: Bool,+b: Bool,accepted: {same_bags(a,b) == True{} : Bool}) -> Arguments.Encoded(Bool,Edge,collision_indices,collision_evaluate,a,b):
  Arguments.to_encoded(Bool,Edge,collision_indices,collision_evaluate,a,b,collision_arguments_same(a,b))

# [proof->req~predicate-key~1]
def same_bags_complete(+a: Bool,+b: Bool,bags: Arguments.Encoded(Bool,Edge,collision_indices,collision_evaluate,a,b)) -> {same_bags(a,b) == True{} : Bool}:
  {==}

type Listed<-f: Bool,-i: Bool> is Data:
  FirstOccurrence{+same: {original_link(f,i) == original_link(f,False{}) : Vertex.Box<Dependent.Head<Bool,collision_indices>>}}
  SecondOccurrence{+same: {original_link(f,i) == original_link(f,True{}) : Vertex.Box<Dependent.Head<Bool,collision_indices>>}}

# Every original arity arrow occurs once in the observed list; the generic
# Arguments.bridge transfers this complete family to the actual encoded fiber.
# [proof->req~span-family-correspondence~1]
def occurrences_complete(+f: Bool,+i: Bool) -> Listed<f,i>:
  match i:
    case False{}: FirstOccurrence{{==}}
    case True{}: SecondOccurrence{{==}}

def empty_live(+f: Empty) -> Fn.RealizationAt(Empty,Formula.Code<Symbol,vertices,edges,Bool,Edge>,Fn.Code{empty_decode},f):
  match f:

def empty_argument_live(+f: Empty) -> @+i: edges(Formula.symbol(Symbol,vertices,edges,Bool,Edge,empty_decode(f))) -> (&e: Edge -> {e == empty_evaluate(f,i) : Edge}):
  match f:

def empty_argument_target(+f: Empty) -> @+i: edges(Formula.symbol(Symbol,vertices,edges,Bool,Edge,empty_decode(f))) ->
    Fn.At(edges(Formula.symbol(Symbol,vertices,edges,Bool,Edge,empty_decode(f))),Edge,Graph.edge_code(vertices(Formula.symbol(Symbol,vertices,edges,Bool,Edge,empty_decode(f))),edges(Formula.symbol(Symbol,vertices,edges,Bool,Edge,empty_decode(f))),Bool,Edge,Formula.binding(Symbol,vertices,edges,Bool,Edge,empty_decode(f))),i,empty_evaluate(f,i)):
  match f:

# [proof->req~formalcd-metamodel-realization~1]
def empty_admitted() -> Packet.Admitted(ambient(Empty),empty_packet()):
  admit(Empty,empty_decode,empty_evaluate,empty_live,Exact.Exact{empty_argument_live,empty_argument_target})

def zero_argument_live(+f: Unit,+i: Empty) -> &e: Edge -> {e == zero_evaluate(f,i) : Edge}:
  match i:

def zero_argument_target(+f: Unit,+i: Empty) -> Fn.At(Empty,Edge,Fn.Code{Logic.absurd(Edge)},i,zero_evaluate(f,i)):
  match i:

# [proof->req~formalcd-metamodel-realization~1]
def zero_admitted() -> Packet.Admitted(ambient(Unit),zero_packet()):
  admit(Unit,zero_decode,zero_evaluate,f => (zero_decode(f),{==}),Exact.Exact{zero_argument_live,zero_argument_target})

def mixed_argument_live(+f: Bool) -> @+i: edges(Formula.symbol(Symbol,vertices,edges,Bool,Edge,mixed_decode(f))) -> (&e: Edge -> {e == mixed_evaluate(f,i) : Edge}):
  match f:
    case False{}: i => zero_argument_live(Unit{},i)
    case True{}: i => (repeated_edge(i),{==})

def mixed_argument_target(+f: Bool) -> @+i: edges(Formula.symbol(Symbol,vertices,edges,Bool,Edge,mixed_decode(f))) ->
    Fn.At(edges(Formula.symbol(Symbol,vertices,edges,Bool,Edge,mixed_decode(f))),Edge,Graph.edge_code(vertices(Formula.symbol(Symbol,vertices,edges,Bool,Edge,mixed_decode(f))),edges(Formula.symbol(Symbol,vertices,edges,Bool,Edge,mixed_decode(f))),Bool,Edge,Formula.binding(Symbol,vertices,edges,Bool,Edge,mixed_decode(f))),i,mixed_evaluate(f,i)):
  match f:
    case False{}: i => zero_argument_target(Unit{},i)
    case True{}: i => {==}

# [proof->req~formalcd-metamodel-realization~1]
def mixed_admitted() -> Packet.Admitted(ambient(Bool),mixed_packet()):
  admit(Bool,mixed_decode,mixed_evaluate,f => (mixed_decode(f),{==}),Exact.Exact{mixed_argument_live,mixed_argument_target})
