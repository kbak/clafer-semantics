import Base
import ../semantic/Function.bend as Fn
import ../semantic/Graph.bend as Graph
import ../semantic/Diagram.bend as Diagram
import ../semantic/Semantics.bend as Semantics
import ../semantic/Fixture.bend as Logic
import ../restriction/Model.bend as Model
import ../span/Span.bend as Raw
import ../admitted/Span.bend as Ends
import ../support/Core.bend as Key
import ../inclusion/Inclusion.bend as Literal
import ../ambient/Vertex.bend as Vertex
import ../ambient/Arrow.bend as Arrow
import ../ambient/Binding.bend as Ambient
import ../signature/Arity.bend as Arity
import ../signature/Index.bend as Index
import ../signature/Vocabulary.bend as Vocabulary
import ../coverage/Family.bend as Family
import ../coverage/Meaning.bend as Coverage
import ./Packet.bend as Packet
import ./Dispatch.bend as Dispatch
import ./Concrete.bend as Concrete
import ./Witness.bend as Witness

def I() -> Data:
  Index.At(2n)

def V() -> Data:
  Arity.Fan<I()>

def first() -> I():
  Index.zero(1n)

def second() -> I():
  Index.next(1n,Index.zero(0n))

def first_tag(i: I()) -> Bool:
  match i:
    case Index.ZeroIndex{}:
      False{}
    case Index.NextIndex{j}:
      True{}

def different(same: {first() == second() : I()}) -> Empty:
  Logic.false_true(Equal.cong(I(),Bool,first_tag,first(),second(),same))

def Members(-U: Data, i: I()) -> Vertex.Code<U>:
  Vertex.whole(U)

def Heads(-U: Data, i: I()) -> Data:
  Vertex.Box<U>

def family(-U: Data) -> Family.Code<I(),Vertex.Box<U>,Packet.Carriers(U,I(),Members(U)),Heads(U),Heads(U)>:
  Family.Code{i => x => x,i => x => x,i => x => x}

# Every argument binds the same literal identity span, including its source set.
def repeated(-U: Data) -> Packet.FanIn<U,2n>:
  Packet.FanIn{Vertex.whole(U),Members(U),Heads(U),Heads(U),family(U)}

def identity_span(-U: Data) -> Raw.Code<Vertex.Box<U>,Vertex.Box<U>,Vertex.Box<U>>:
  Raw.Code{Fn.identity(Vertex.Box<U>),Fn.identity(Vertex.Box<U>)}

def identity_arrow(-U: Data) -> Arrow.Code<U>:
  Arrow.Code{Vertex.whole(U),Vertex.whole(U),Vertex.Box<U>,Vertex.Box<U>,identity_span(U),Fn.identity(Vertex.Box<U>)}

def identity_respect(-U: Data, +x: Vertex.Box<U>, +y: Vertex.Box<U>, +same: {x == y : Vertex.Box<U>}) -> Ends.Ends<Vertex.Box<U>,Vertex.Box<U>,Vertex.Box<U>,Vertex.Box<U>,identity_span(U),identity_span(U),x,y>:
  Ends.Ends{same,same}

def identity_valid(-U: Data) -> Arrow.Valid(U,identity_arrow(U)):
  Arrow.admit(U,Vertex.whole(U),Vertex.whole(U),Vertex.Box<U>,Vertex.Box<U>,identity_span(U),Fn.identity(Vertex.Box<U>),
    Vertex.whole_valid(U),Vertex.whole_valid(U),
    ((Fn.realize_identity(Vertex.Box<U>),Fn.realize_identity(Vertex.Box<U>)),
     (Fn.realize_identity(Vertex.Box<U>),x => y => same => identity_respect(U,x,y,same))))

def repeated_code(-U: Data) -> Graph.Code<V(),I(),Vertex.Code<U>,Arrow.Code<U>>:
  Packet.fan_in_code(U,2n,repeated(U))

def repeated_valid(-U: Data) -> Graph.Valid(V(),I(),Vertex.Code<U>,Arrow.Code<U>,Arity.fan_in(2n),Ambient.shape(U),repeated_code(U)):
  (v => (Packet.fan_vertex(U,I(),Vertex.whole(U),Members(U),v),{==}),
   i => (identity_arrow(U),({==},({==},{==}))))

def repeated_vertex(-U: Data, +v: V()) -> Ambient.VertexAt(U,V(),Fn.Code{Packet.fan_vertex(U,I(),Vertex.whole(U),Members(U))},v):
  match v:
    case Arity.Center{}:
      (Vertex.whole(U),({==},Vertex.whole_valid(U)))
    case Arity.Member{i}:
      (Vertex.whole(U),({==},Vertex.whole_valid(U)))

def repeated_admission(-U: Data) -> Ambient.Valid(U,V(),I(),Arity.fan_in(2n),repeated_code(U)):
  (repeated_valid(U),(v => repeated_vertex(U,v),i => (identity_arrow(U),({==},identity_valid(U)))))

# [proof->req~predicate-interpretation~1]
def repeated_cover(-U: Data) -> Dispatch.cover(U,2n,repeated(U)):
  b => (first(),(Vertex.Box{b},{==}))

# Target-only disjointness rejects repeated nonempty arguments.
# [proof->req~predicate-interpretation~1]
def repeated_rejected(-U: Data, +u: U, proof: Dispatch.disjoint(U,2n,repeated(U))) -> Empty:
  different(proof(first(),second(),Vertex.Box{Vertex.Box{u}},Vertex.Box{Vertex.Box{u}},{==}))

# [proof->req~predicate-interpretation~1]
def repeated_meaning(-U: Data) -> Concrete.Meaning(U,Vocabulary.Cover{2n},repeated_code(U)):
  Concrete.introduce(U,Vocabulary.Cover{2n},repeated(U),repeated_admission(U),repeated_cover(U))

# Reading the actual witness chosen by Cover exposes its index and link.
def cover_index(-U: Data, -b: Vertex.Box<U>, result: Coverage.At(I(),Vertex.Box<U>,Packet.Carriers(U,I(),Members(U)),Packet.Boxes(I(),Heads(U)),Packet.Boxes(I(),Heads(U)),Packet.wrap_in(I(),Vertex.Box<U>,Packet.Carriers(U,I(),Members(U)),Heads(U),Heads(U),family(U)),b)) -> Nat:
  match result:
    case (i,(h,same)):
      Index.value(2n,i)

def cover_value(-U: Data, -b: Vertex.Box<U>, result: Coverage.At(I(),Vertex.Box<U>,Packet.Carriers(U,I(),Members(U)),Packet.Boxes(I(),Heads(U)),Packet.Boxes(I(),Heads(U)),Packet.wrap_in(I(),Vertex.Box<U>,Packet.Carriers(U,I(),Members(U)),Heads(U),Heads(U),family(U)),b)) -> U:
  match result:
    case (i,(h,same)):
      Vertex.unbox(U,Vertex.unbox(Vertex.Box<U>,h))

def chosen_index(-U: Data, +u: U) -> Nat:
  cover_index(U,Vertex.Box{u},repeated_cover(U)(Vertex.Box{u}))

def chosen_value(-U: Data, +u: U) -> U:
  cover_value(U,Vertex.Box{u},repeated_cover(U)(Vertex.Box{u}))

def collapse_vertex(x: V()) -> V():
  match x:
    case Arity.Center{}:
      Arity.Center{}
    case Arity.Member{i}:
      Arity.Member{first()}

def collapse() -> Graph.Code<V(),I(),V(),I()>:
  Graph.Code{Fn.Code{collapse_vertex},Fn.Code{i => first()}}

def collapse_valid() -> Graph.Valid(V(),I(),V(),I(),Arity.fan_in(2n),Arity.fan_in(2n),collapse()):
  (v => (collapse_vertex(v),{==}),i => (first(),({==},({==},{==}))))

def collapse_not_identity(same: Graph.Same(V(),I(),V(),I(),collapse(),Graph.identity(V(),I()))) -> Empty:
  match same:
    case (vertices,edges):
      different(edges(second()))

def AtTwo(+n: Nat, +fixed: Graph.Code<V(),I(),V(),I()>, b: Graph.Code<Arity.Fan<Index.At(n)>,Index.At(n),V(),I()>) -> Type:
  match n:
    case 0n:
      Empty
    case 1n+k:
      match k:
        case 0n:
          Empty
        case 1n+j:
          match j:
            case 0n:
              Graph.Same(V(),I(),V(),I(),b,fixed)
            case 1n+rest:
              Empty

def Declaration(+fixed: Graph.Code<V(),I(),V(),I()>, p: Vocabulary.Symbol, b: Graph.Code<Arity.vertices(p),Arity.edges(p),V(),I()>) -> Type:
  match p:
    case Vocabulary.Cover{n}:
      AtTwo(n,fixed,b)
    case Vocabulary.Inverse{}:
      Empty
    case Vocabulary.Commutation{}:
      Empty
    case Vocabulary.KeyFamily{n}:
      Empty
    case Vocabulary.Disjoint{n}:
      Empty
    case Vocabulary.SetValued{}:
      Empty
    case Vocabulary.Total{}:
      Empty
    case Vocabulary.SingleValued{}:
      Empty
    case Vocabulary.Inclusion{}:
      Empty
    case Vocabulary.TargetMultiplicity{range}:
      Empty
    case Vocabulary.SourceMultiplicity{range}:
      Empty

def Source(p: Vocabulary.Symbol, b: Graph.Code<Arity.vertices(p),Arity.edges(p),V(),I()>) -> Type:
  Declaration(Graph.identity(V(),I()),p,b)

def Target(p: Vocabulary.Symbol, b: Graph.Code<Arity.vertices(p),Arity.edges(p),V(),I()>) -> Type:
  Declaration(collapse(),p,b)

def at_two_ext(+n: Nat, +fixed: Graph.Code<V(),I(),V(),I()>,
    +b: Graph.Code<Arity.Fan<Index.At(n)>,Index.At(n),V(),I()>, +c: Graph.Code<Arity.Fan<Index.At(n)>,Index.At(n),V(),I()>,
    same: Graph.Same(Arity.Fan<Index.At(n)>,Index.At(n),V(),I(),b,c), member: AtTwo(n,fixed,b)) -> AtTwo(n,fixed,c):
  match n:
    case 0n:
      member
    case 1n+k:
      match k:
        case 0n:
          member
        case 1n+j:
          match j:
            case 0n:
              Graph.trans(V(),I(),V(),I(),c,b,fixed,Graph.sym(V(),I(),V(),I(),b,c,same),member)
            case 1n+rest:
              member

def declaration_ext(+fixed: Graph.Code<V(),I(),V(),I()>, +p: Vocabulary.Symbol,
    +b: Graph.Code<Arity.vertices(p),Arity.edges(p),V(),I()>, +c: Graph.Code<Arity.vertices(p),Arity.edges(p),V(),I()>,
    same: Graph.Same(Arity.vertices(p),Arity.edges(p),V(),I(),b,c), member: Declaration(fixed,p,b)) -> Declaration(fixed,p,c):
  match p:
    case Vocabulary.Cover{n}:
      at_two_ext(n,fixed,b,c,same,member)
    case Vocabulary.Inverse{}:
      member
    case Vocabulary.Commutation{}:
      member
    case Vocabulary.KeyFamily{n}:
      member
    case Vocabulary.Disjoint{n}:
      member
    case Vocabulary.SetValued{}:
      member
    case Vocabulary.Total{}:
      member
    case Vocabulary.SingleValued{}:
      member
    case Vocabulary.Inclusion{}:
      member
    case Vocabulary.TargetMultiplicity{range}:
      member
    case Vocabulary.SourceMultiplicity{range}:
      member

def source_object() -> Diagram.Object<Vocabulary.Symbol,Arity.vertices,Arity.edges,V(),I()>:
  Diagram.Object{Arity.fan_in(2n),Arity.fan_in_valid(2n),Source,p => b => c => same => member => declaration_ext(Graph.identity(V(),I()),p,b,c,same,member)}

def target_object() -> Diagram.Object<Vocabulary.Symbol,Arity.vertices,Arity.edges,V(),I()>:
  Diagram.Object{Arity.fan_in(2n),Arity.fan_in_valid(2n),Target,p => b => c => same => member => declaration_ext(collapse(),p,b,c,same,member)}

def source_declaration() -> Diagram.Declared(Vocabulary.Symbol,Arity.vertices,Arity.edges,Arity.shape,V(),I(),Arity.fan_in(2n),Source,Vocabulary.Cover{2n},Graph.identity(V(),I())):
  (Graph.valid_identity(V(),I(),Arity.fan_in(2n)),Graph.refl(V(),I(),V(),I(),Graph.identity(V(),I())))

def cover_preserves(+n: Nat, +b: Graph.Code<Arity.Fan<Index.At(n)>,Index.At(n),V(),I()>,
    member: AtTwo(n,Graph.identity(V(),I()),b)) ->
    AtTwo(n,collapse(),Graph.compose(Arity.Fan<Index.At(n)>,Index.At(n),V(),I(),V(),I(),b,collapse())):
  match n:
    case 0n:
      member
    case 1n+k:
      match k:
        case 0n:
          member
        case 1n+j:
          match j:
            case 0n:
              Graph.post_cong(V(),I(),V(),I(),V(),I(),b,Graph.identity(V(),I()),collapse(),member)
            case 1n+rest:
              member

def preserves_member(+p: Vocabulary.Symbol, +b: Graph.Code<Arity.vertices(p),Arity.edges(p),V(),I()>,
    member: Source(p,b)) ->
    Target(p,Graph.compose(Arity.vertices(p),Arity.edges(p),V(),I(),V(),I(),b,collapse())):
  match p:
    case Vocabulary.Cover{n}:
      cover_preserves(n,b,member)
    case Vocabulary.Inverse{}:
      member
    case Vocabulary.Commutation{}:
      member
    case Vocabulary.KeyFamily{n}:
      member
    case Vocabulary.Disjoint{n}:
      member
    case Vocabulary.SetValued{}:
      member
    case Vocabulary.Total{}:
      member
    case Vocabulary.SingleValued{}:
      member
    case Vocabulary.Inclusion{}:
      member
    case Vocabulary.TargetMultiplicity{range}:
      member
    case Vocabulary.SourceMultiplicity{range}:
      member

def collapse_preserves(+p: Vocabulary.Symbol, +b: Graph.Code<Arity.vertices(p),Arity.edges(p),V(),I()>,
    dec: Diagram.Declared(Vocabulary.Symbol,Arity.vertices,Arity.edges,Arity.shape,V(),I(),Arity.fan_in(2n),Source,p,b)) ->
    Diagram.Declared(Vocabulary.Symbol,Arity.vertices,Arity.edges,Arity.shape,V(),I(),Arity.fan_in(2n),Target,p,Graph.compose(Arity.vertices(p),Arity.edges(p),V(),I(),V(),I(),b,collapse())):
  match dec:
    case (valid,member):
      (Graph.valid_compose(Arity.vertices(p),Arity.edges(p),V(),I(),V(),I(),Arity.shape(p),Arity.fan_in(2n),Arity.fan_in(2n),b,collapse(),valid,collapse_valid()),
       preserves_member(p,b,member))

# [proof->req~dpgraph-model-reduct~1]
def collapse_hom() -> Diagram.Hom<Vocabulary.Symbol,Arity.vertices,Arity.edges,Arity.shape,V(),I(),V(),I(),Arity.fan_in(2n),Arity.fan_in(2n),Source,Target>:
  Diagram.Hom{collapse(),collapse_valid(),p => b => dec => collapse_preserves(p,b,dec)}

def collapse_vertex_same(-U: Data, +v: V()) -> {Packet.fan_vertex(U,I(),Vertex.whole(U),Members(U),v) == Packet.fan_vertex(U,I(),Vertex.whole(U),Members(U),collapse_vertex(v)) : Vertex.Code<U>}:
  match v:
    case Arity.Center{}:
      {==}
    case Arity.Member{i}:
      {==}

def collapse_same(-U: Data) -> Graph.Same(V(),I(),Vertex.Code<U>,Arrow.Code<U>,repeated_code(U),Graph.compose(V(),I(),V(),I(),Vertex.Code<U>,Arrow.Code<U>,collapse(),repeated_code(U))):
  (v => collapse_vertex_same(U,v),i => {==})

def cover_holds(-U: Data, +n: Nat, +b: Graph.Code<Arity.Fan<Index.At(n)>,Index.At(n),V(),I()>, member: AtTwo(n,collapse(),b)) ->
    Concrete.Meaning(U,Vocabulary.Cover{n},Graph.compose(Arity.Fan<Index.At(n)>,Index.At(n),V(),I(),Vertex.Code<U>,Arrow.Code<U>,b,repeated_code(U))):
  match n:
    case 0n:
      Logic.absurd(Concrete.Meaning(U,Vocabulary.Cover{0n},Graph.compose(Arity.Fan<Index.At(0n)>,Index.At(0n),V(),I(),Vertex.Code<U>,Arrow.Code<U>,b,repeated_code(U))),member)
    case 1n+k:
      match k:
        case 0n:
          Logic.absurd(Concrete.Meaning(U,Vocabulary.Cover{1n},Graph.compose(Arity.Fan<Index.At(1n)>,Index.At(1n),V(),I(),Vertex.Code<U>,Arrow.Code<U>,b,repeated_code(U))),member)
        case 1n+j:
          match j:
            case 0n:
              Concrete.respects(U)(Vocabulary.Cover{2n},repeated_code(U),Graph.compose(V(),I(),V(),I(),Vertex.Code<U>,Arrow.Code<U>,b,repeated_code(U)),
                Graph.trans(V(),I(),Vertex.Code<U>,Arrow.Code<U>,repeated_code(U),Graph.compose(V(),I(),V(),I(),Vertex.Code<U>,Arrow.Code<U>,collapse(),repeated_code(U)),Graph.compose(V(),I(),V(),I(),Vertex.Code<U>,Arrow.Code<U>,b,repeated_code(U)),
                  collapse_same(U),Graph.sym(V(),I(),Vertex.Code<U>,Arrow.Code<U>,Graph.compose(V(),I(),V(),I(),Vertex.Code<U>,Arrow.Code<U>,b,repeated_code(U)),Graph.compose(V(),I(),V(),I(),Vertex.Code<U>,Arrow.Code<U>,collapse(),repeated_code(U)),
                    Graph.post_cong(V(),I(),V(),I(),Vertex.Code<U>,Arrow.Code<U>,b,collapse(),repeated_code(U),member))),repeated_meaning(U))
            case 1n+rest:
              Logic.absurd(Concrete.Meaning(U,Vocabulary.Cover{3n+rest},Graph.compose(Arity.Fan<Index.At(3n+rest)>,Index.At(3n+rest),V(),I(),Vertex.Code<U>,Arrow.Code<U>,b,repeated_code(U))),member)

def target_member(-U: Data, +p: Vocabulary.Symbol, +b: Graph.Code<Arity.vertices(p),Arity.edges(p),V(),I()>,
    member: Target(p,b)) ->
    Semantics.CodeSatisfies(Vocabulary.Symbol,Arity.vertices,Arity.edges,V(),I(),Vertex.Code<U>,Arrow.Code<U>,Concrete.Meaning(U),p,b,repeated_code(U)):
  match p:
    case Vocabulary.Cover{n}:
      cover_holds(U,n,b,member)
    case Vocabulary.Inverse{}:
      Logic.absurd(Concrete.Meaning(U,Vocabulary.Inverse{},Graph.compose(Arity.vertices(Vocabulary.Inverse{}),Arity.edges(Vocabulary.Inverse{}),V(),I(),Vertex.Code<U>,Arrow.Code<U>,b,repeated_code(U))),member)
    case Vocabulary.Commutation{}:
      Logic.absurd(Concrete.Meaning(U,Vocabulary.Commutation{},Graph.compose(Arity.vertices(Vocabulary.Commutation{}),Arity.edges(Vocabulary.Commutation{}),V(),I(),Vertex.Code<U>,Arrow.Code<U>,b,repeated_code(U))),member)
    case Vocabulary.KeyFamily{n}:
      Logic.absurd(Concrete.Meaning(U,Vocabulary.KeyFamily{n},Graph.compose(Arity.vertices(Vocabulary.KeyFamily{n}),Arity.edges(Vocabulary.KeyFamily{n}),V(),I(),Vertex.Code<U>,Arrow.Code<U>,b,repeated_code(U))),member)
    case Vocabulary.Disjoint{n}:
      Logic.absurd(Concrete.Meaning(U,Vocabulary.Disjoint{n},Graph.compose(Arity.vertices(Vocabulary.Disjoint{n}),Arity.edges(Vocabulary.Disjoint{n}),V(),I(),Vertex.Code<U>,Arrow.Code<U>,b,repeated_code(U))),member)
    case Vocabulary.SetValued{}:
      Logic.absurd(Concrete.Meaning(U,Vocabulary.SetValued{},Graph.compose(Arity.vertices(Vocabulary.SetValued{}),Arity.edges(Vocabulary.SetValued{}),V(),I(),Vertex.Code<U>,Arrow.Code<U>,b,repeated_code(U))),member)
    case Vocabulary.Total{}:
      Logic.absurd(Concrete.Meaning(U,Vocabulary.Total{},Graph.compose(Arity.vertices(Vocabulary.Total{}),Arity.edges(Vocabulary.Total{}),V(),I(),Vertex.Code<U>,Arrow.Code<U>,b,repeated_code(U))),member)
    case Vocabulary.SingleValued{}:
      Logic.absurd(Concrete.Meaning(U,Vocabulary.SingleValued{},Graph.compose(Arity.vertices(Vocabulary.SingleValued{}),Arity.edges(Vocabulary.SingleValued{}),V(),I(),Vertex.Code<U>,Arrow.Code<U>,b,repeated_code(U))),member)
    case Vocabulary.Inclusion{}:
      Logic.absurd(Concrete.Meaning(U,Vocabulary.Inclusion{},Graph.compose(Arity.vertices(Vocabulary.Inclusion{}),Arity.edges(Vocabulary.Inclusion{}),V(),I(),Vertex.Code<U>,Arrow.Code<U>,b,repeated_code(U))),member)
    case Vocabulary.TargetMultiplicity{range}:
      Logic.absurd(Concrete.Meaning(U,Vocabulary.TargetMultiplicity{range},Graph.compose(Arity.vertices(Vocabulary.TargetMultiplicity{range}),Arity.edges(Vocabulary.TargetMultiplicity{range}),V(),I(),Vertex.Code<U>,Arrow.Code<U>,b,repeated_code(U))),member)
    case Vocabulary.SourceMultiplicity{range}:
      Logic.absurd(Concrete.Meaning(U,Vocabulary.SourceMultiplicity{range},Graph.compose(Arity.vertices(Vocabulary.SourceMultiplicity{range}),Arity.edges(Vocabulary.SourceMultiplicity{range}),V(),I(),Vertex.Code<U>,Arrow.Code<U>,b,repeated_code(U))),member)


def target_holds(-U: Data, +p: Vocabulary.Symbol, +b: Graph.Code<Arity.vertices(p),Arity.edges(p),V(),I()>,
    dec: Diagram.Declared(Vocabulary.Symbol,Arity.vertices,Arity.edges,Arity.shape,V(),I(),Arity.fan_in(2n),Target,p,b)) ->
    Semantics.CodeSatisfies(Vocabulary.Symbol,Arity.vertices,Arity.edges,V(),I(),Vertex.Code<U>,Arrow.Code<U>,Concrete.Meaning(U),p,b,repeated_code(U)):
  match dec:
    case (valid,member):
      target_member(U,p,b,member)

# [proof->req~dpgraph-model-reduct~1]
def target_model(-U: Data) -> Model.Model<Vocabulary.Symbol,Arity.vertices,Arity.edges,Arity.shape,V(),I(),Vertex.Code<U>,Arrow.Code<U>,Arity.fan_in(2n),Ambient.shape(U),Target,Concrete.Meaning(U)>:
  Model.Model{repeated_code(U),repeated_valid(U),p => b => dec => target_holds(U,p,b,dec)}

# [proof->req~dpgraph-model-reduct~1]
def restricted_model(-U: Data) -> Model.Model<Vocabulary.Symbol,Arity.vertices,Arity.edges,Arity.shape,V(),I(),Vertex.Code<U>,Arrow.Code<U>,Arity.fan_in(2n),Ambient.shape(U),Source,Concrete.Meaning(U)>:
  Model.reduct(Vocabulary.Symbol,Arity.vertices,Arity.edges,Arity.shape,V(),I(),V(),I(),Vertex.Code<U>,Arrow.Code<U>,Arity.fan_in(2n),Arity.fan_in(2n),Ambient.shape(U),Source,Target,Concrete.Meaning(U),collapse_hom(),target_model(U))

# Global admission accompanies the same concrete model map, including all vertices.
def target_admitted(-U: Data) -> Ambient.Binding<U,V(),I(),Arity.fan_in(2n)>:
  Ambient.Binding{repeated_code(U),repeated_admission(U)}

def restricted_admitted(-U: Data) -> Ambient.Binding<U,V(),I(),Arity.fan_in(2n)>:
  Ambient.restrict(U,V(),I(),V(),I(),Arity.fan_in(2n),Arity.fan_in(2n),collapse(),collapse_valid(),
    Graph.realizes(V(),I(),V(),I(),Arity.fan_in(2n),Arity.fan_in(2n),collapse(),collapse_valid()),target_admitted(U))

def admitted_code(-U: Data, binding: Ambient.Binding<U,V(),I(),Arity.fan_in(2n)>) -> Graph.Code<V(),I(),Vertex.Code<U>,Arrow.Code<U>>:
  match binding:
    case Ambient.Binding{code,valid}:
      code

def restricted_satisfies_at(-U: Data,
    model: Model.Model<Vocabulary.Symbol,Arity.vertices,Arity.edges,Arity.shape,V(),I(),Vertex.Code<U>,Arrow.Code<U>,Arity.fan_in(2n),Ambient.shape(U),Source,Concrete.Meaning(U)>) ->
    Semantics.CodeSatisfies(Vocabulary.Symbol,Arity.vertices,Arity.edges,V(),I(),Vertex.Code<U>,Arrow.Code<U>,Concrete.Meaning(U),Vocabulary.Cover{2n},Graph.identity(V(),I()),
      Model.underlying(Vocabulary.Symbol,Arity.vertices,Arity.edges,Arity.shape,V(),I(),Vertex.Code<U>,Arrow.Code<U>,Arity.fan_in(2n),Ambient.shape(U),Source,Concrete.Meaning(U),model)):
  match model:
    case Model.Model{code,valid,holds}:
      holds(Vocabulary.Cover{2n},Graph.identity(V(),I()),source_declaration())

def restricted_satisfies(-U: Data) -> Concrete.Meaning(U,Vocabulary.Cover{2n},Graph.compose(V(),I(),V(),I(),Vertex.Code<U>,Arrow.Code<U>,collapse(),repeated_code(U))):
  restricted_satisfies_at(U,restricted_model(U))

# Observe the primitive packet actually retained by the satisfying model.
def fold_evidence(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -W: Data, -F: Data,
    -P: @p: S -> @b: Graph.Code<A(p),R(p),W,F> -> Type,
    -p: S, -binding: Graph.Code<A(p),R(p),W,F>, -D: Data,
    consume: @+diagram: Graph.Code<A(p),R(p),W,F> -> P(p,diagram) -> D,
    proof: Witness.Evidence<S,A,R,W,F,P,p,binding>) -> D:
  match proof:
    case Witness.Evidence{diagram,primitive,equal}:
      consume(diagram,primitive)

def primitive_center(-U: Data, -b: Graph.Code<V(),I(),Vertex.Code<U>,Arrow.Code<U>>, proof: Concrete.Primitive<U,Vocabulary.Cover{2n},b>) -> Vertex.Code<U>:
  match proof:
    case Concrete.Primitive{packet,same,admission,evidence}:
      match packet:
        case Packet.FanIn{center,members,H,I,family}:
          center

def evidence_center(-U: Data, -b: Graph.Code<V(),I(),Vertex.Code<U>,Arrow.Code<U>>, proof: Concrete.Meaning(U,Vocabulary.Cover{2n},b)) -> Vertex.Code<U>:
  fold_evidence(Vocabulary.Symbol,Arity.vertices,Arity.edges,Vertex.Code<U>,Arrow.Code<U>,Concrete.primitive(U),Vocabulary.Cover{2n},b,Vertex.Code<U>,diagram => primitive => primitive_center(U,diagram,primitive),proof)

def restricted_center(-U: Data) -> Vertex.Code<U>:
  evidence_center(U,Graph.compose(V(),I(),V(),I(),Vertex.Code<U>,Arrow.Code<U>,collapse(),repeated_code(U)),restricted_satisfies(U))

def restricted_value(+n: Nat) -> Nat:
  Fn.observe(Vertex.Carrier(Nat,restricted_center(Nat)),Nat,Vertex.embedding(Nat,restricted_center(Nat)),Vertex.Box{n},x => (Vertex.unbox(Nat,x),{==}))

def collapse_read(+code: Graph.Code<V(),I(),V(),I()>, +i: I(), live: Graph.Realizes(V(),I(),V(),I(),code)) -> I():
  match code:
    case Graph.Code{vertices,edges}:
      match live:
        case (live_vertices,live_edges):
          Fn.observe(I(),I(),edges,i,live_edges)

def collapsed_index(+i: I()) -> Nat:
  Index.value(2n,collapse_read(collapse(),i,Graph.realizes(V(),I(),V(),I(),Arity.fan_in(2n),Arity.fan_in(2n),collapse(),collapse_valid())))

def parallel_span() -> Raw.Code<Vertex.Box<Unit>,Vertex.Box<Unit>,Bool>:
  Raw.Code{Fn.Code{x => Vertex.Box{Unit{}}},Fn.Code{x => Vertex.Box{Unit{}}}}

def parallel() -> Packet.Unary<Unit>:
  Packet.Unary{Vertex.whole(Unit),Vertex.whole(Unit),Packet.Edge{Bool,Bool,parallel_span(),Fn.identity(Bool)}}

def parallel_valid() -> Arrow.Valid(Unit,Packet.unary_edge(Unit,parallel(),Unit{})):
  Arrow.admit(Unit,Vertex.whole(Unit),Vertex.whole(Unit),Bool,Bool,parallel_span(),Fn.identity(Bool),Vertex.whole_valid(Unit),Vertex.whole_valid(Unit),
    ((x => (Vertex.Box{Unit{}},{==}),x => (Vertex.Box{Unit{}},{==})),
     (Fn.realize_identity(Bool),x => y => same => Ends.Ends{{==},{==}})))

# [proof->req~predicate-interpretation~1]
def parallel_not_set(proof: Dispatch.set_valued(Unit,parallel())) -> Empty:
  Logic.false_true(Equal.cong(Vertex.Box<Bool>,Bool,Vertex.unbox(Bool),Vertex.Box{False{}},Vertex.Box{True{}},
    proof(Vertex.Box{False{}},Vertex.Box{True{}},Ends.Ends{{==},{==}})))

def ZeroMembers(-U: Data, i: Index.At(0n)) -> Vertex.Code<U>:
  Vertex.whole(U)

def ZeroHeads(i: Index.At(0n)) -> Data:
  Empty

def empty_value(-A: Data, x: Empty) -> A:
  match x:

def zero_family(-U: Data) -> Family.Code<Index.At(0n),Vertex.Box<U>,Packet.Carriers(U,Index.At(0n),ZeroMembers(U)),ZeroHeads,ZeroHeads>:
  Family.Code{i => x => empty_value(Vertex.Box<U>,x),i => x => empty_value(Vertex.Box<U>,x),i => x => x}

def zero(-U: Data) -> Packet.FanIn<U,0n>:
  Packet.FanIn{Vertex.whole(U),ZeroMembers(U),ZeroHeads,ZeroHeads,zero_family(U)}

def zero_code(-U: Data) -> Graph.Code<Arity.Fan<Index.At(0n)>,Index.At(0n),Vertex.Code<U>,Arrow.Code<U>>:
  Packet.fan_in_code(U,0n,zero(U))

def zero_valid(-U: Data) -> Graph.Valid(Arity.Fan<Index.At(0n)>,Index.At(0n),Vertex.Code<U>,Arrow.Code<U>,Arity.fan_in(0n),Ambient.shape(U),zero_code(U)):
  (v => (Packet.fan_vertex(U,Index.At(0n),Vertex.whole(U),ZeroMembers(U),v),{==}),
   i => Logic.absurd(Graph.EdgeAt(Arity.Fan<Index.At(0n)>,Index.At(0n),Vertex.Code<U>,Arrow.Code<U>,Arity.fan_in(0n),Ambient.shape(U),zero_code(U),i),i))

def zero_vertex(-U: Data, +v: Arity.Fan<Index.At(0n)>) -> Ambient.VertexAt(U,Arity.Fan<Index.At(0n)>,Fn.Code{Packet.fan_vertex(U,Index.At(0n),Vertex.whole(U),ZeroMembers(U))},v):
  match v:
    case Arity.Center{}:
      (Vertex.whole(U),({==},Vertex.whole_valid(U)))
    case Arity.Member{i}:
      Logic.absurd(Ambient.VertexAt(U,Arity.Fan<Index.At(0n)>,Fn.Code{Packet.fan_vertex(U,Index.At(0n),Vertex.whole(U),ZeroMembers(U))},Arity.Member{i}),i)

def zero_admission(-U: Data) -> Ambient.Valid(U,Arity.Fan<Index.At(0n)>,Index.At(0n),Arity.fan_in(0n),zero_code(U)):
  (zero_valid(U),(v => zero_vertex(U,v),i => Logic.absurd(Ambient.ArrowAt(U,Index.At(0n),Graph.edge_code(Arity.Fan<Index.At(0n)>,Index.At(0n),Vertex.Code<U>,Arrow.Code<U>,zero_code(U)),i),i)))

# The isolated central set is still part of the full admitted binding.
def zero_center(-U: Data) -> Vertex.Code<U>:
  Ambient.read_vertex(U,Arity.Fan<Index.At(0n)>,Fn.Code{Packet.fan_vertex(U,Index.At(0n),Vertex.whole(U),ZeroMembers(U))},Arity.Center{},zero_vertex(U,Arity.Center{}))

def zero_value(+b: Bool) -> Bool:
  Fn.observe(Vertex.Carrier(Bool,zero_center(Bool)),Bool,Vertex.embedding(Bool,zero_center(Bool)),Vertex.Box{b},x => (Vertex.unbox(Bool,x),{==}))

def zero_disjoint(-U: Data) -> Dispatch.disjoint(U,0n,zero(U)):
  i => j => h => k => same => Logic.absurd({i == j : Index.At(0n)},i)

def zero_result(-U: Data, -b: Vertex.Box<U>, result: Coverage.At(Index.At(0n),Vertex.Box<U>,Packet.Carriers(U,Index.At(0n),ZeroMembers(U)),Packet.Boxes(Index.At(0n),ZeroHeads),Packet.Boxes(Index.At(0n),ZeroHeads),Packet.wrap_in(Index.At(0n),Vertex.Box<U>,Packet.Carriers(U,Index.At(0n),ZeroMembers(U)),ZeroHeads,ZeroHeads,zero_family(U)),b)) -> Empty:
  match result:
    case (i,rest):
      i

def zero_cover_rejected(-U: Data, +u: U, proof: Dispatch.cover(U,0n,zero(U))) -> Empty:
  zero_result(U,Vertex.Box{u},proof(Vertex.Box{u}))

def zero_empty_cover() -> Dispatch.cover(Empty,0n,zero(Empty)):
  b => Logic.absurd(Coverage.At(Index.At(0n),Vertex.Box<Empty>,Packet.Carriers(Empty,Index.At(0n),ZeroMembers(Empty)),Packet.Boxes(Index.At(0n),ZeroHeads),Packet.Boxes(Index.At(0n),ZeroHeads),Packet.wrap_in(Index.At(0n),Vertex.Box<Empty>,Packet.Carriers(Empty,Index.At(0n),ZeroMembers(Empty)),ZeroHeads,ZeroHeads,zero_family(Empty)),b),Vertex.unbox(Empty,b))

def empty_meaning() -> Concrete.Meaning(Empty,Vocabulary.Cover{0n},zero_code(Empty)):
  Concrete.introduce(Empty,Vocabulary.Cover{0n},zero(Empty),zero_admission(Empty),zero_empty_cover())

def moving_span() -> Raw.Code<Vertex.Box<Bool>,Vertex.Box<Bool>,Bool>:
  Raw.Code{Fn.Code{x => Vertex.Box{x}},Fn.Code{x => Vertex.Box{Bool.not(x)}}}

def moving() -> Packet.Unary<Bool>:
  Packet.Unary{Vertex.whole(Bool),Vertex.whole(Bool),Packet.Edge{Bool,Bool,moving_span(),Fn.identity(Bool)}}

def moving_respect(+x: Bool, +y: Bool, +same: {x == y : Bool}) -> Ends.Ends<Vertex.Box<Bool>,Vertex.Box<Bool>,Bool,Bool,moving_span(),moving_span(),x,y>:
  Ends.Ends{Equal.cong(Bool,Vertex.Box<Bool>,z => Vertex.Box{z},x,y,same),Equal.cong(Bool,Vertex.Box<Bool>,z => Vertex.Box{Bool.not(z)},x,y,same)}

def moving_valid() -> Arrow.Valid(Bool,Packet.unary_edge(Bool,moving(),Unit{})):
  Arrow.admit(Bool,Vertex.whole(Bool),Vertex.whole(Bool),Bool,Bool,moving_span(),Fn.identity(Bool),Vertex.whole_valid(Bool),Vertex.whole_valid(Bool),
    ((x => (Vertex.Box{x},{==}),x => (Vertex.Box{Bool.not(x)},{==})),
     (Fn.realize_identity(Bool),x => y => same => moving_respect(x,y,same))))

# An injective permutation is still not literal inclusion of ambient objects.
# [proof->req~predicate-interpretation~1]
def moving_rejected(proof: Dispatch.inclusion(Bool,moving())) -> Empty:
  Logic.false_true(Equal.sym(Bool,True{},False{},
    Literal.to_literal(Bool,Vertex.Box<Bool>,Vertex.Box<Bool>,Vertex.Box<Bool>,Vertex.Box<Bool>,
      Arrow.wrap_span(Vertex.Box<Bool>,Vertex.Box<Bool>,Bool,moving_span()),Arrow.wrap_key(Bool,Bool,Fn.identity(Bool)),
      Vertex.embedding(Bool,Vertex.whole(Bool)),Vertex.embedding(Bool,Vertex.whole(Bool)),
      x => (Vertex.Box{Vertex.unbox(Bool,x)},{==}),
      x => y => same => Arrow.wrap_respect(Vertex.Box<Bool>,Vertex.Box<Bool>,Bool,Bool,moving_span(),Fn.identity(Bool),a => b => eq => moving_respect(a,b,eq),x,y,same),proof)(Vertex.Box{False{}})))

def main() -> List<&2,Nat>:
  [chosen_index(Unit,Unit{}),chosen_value(Nat,5n),collapsed_index(second()),
   Logic.bool_tag(zero_value(False{})),Logic.bool_tag(zero_value(True{})),restricted_value(5n)]
