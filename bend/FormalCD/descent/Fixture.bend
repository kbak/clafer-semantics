import Base
import ./Value.bend as Value
import ./Metadata.bend as Descend
import ./Naming.bend as Naming
import ./Defaults.bend as Defaults
import ./Raw.bend as Result
import ../structure/Supported.bend as Supported
import ../structure/Name.bend as Name
import ../structure/Metadata.bend as Metadata
import ../structure/Arrow.bend as Unary
import ../structure/Raw.bend as Raw
import ../structure/Fixture.bend as Old
import ../vocabulary/Builtins.bend as Builtins
import ../../DPGraph/referent/Image.bend as Image
import ../../DPGraph/referent/Graph.bend as Used
import ../../DPGraph/pushout/Bank.bend as Bank
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Vocabulary.bend as Symbol

# Occurrences carry independent role identities; shared referents drive gluing.
type Vertex is Data:
  Vertex{+copy: Bool,+identity: Nat}

type Edge is Data:
  Edge{+copy: Bool,+identity: Old.Edge}

def vertex_ref(v: Vertex) -> Nat:
  match v:
    case Vertex{copy,identity}: identity

def edge_ref(e: Edge) -> Old.Edge:
  match e:
    case Edge{copy,identity}: identity

def source(e: Edge) -> Vertex:
  match e:
    case Edge{copy,identity}: Vertex{copy,Old.source(identity)}

def target(e: Edge) -> Vertex:
  match e:
    case Edge{copy,identity}: Vertex{copy,Old.target(identity)}

def original() -> Graph.Shape<Vertex,Edge>:
  Graph.Shape{Fn.Code{source},Fn.Code{target}}

def original_valid() -> Graph.ShapeValid(Vertex,Edge,original()):
  (e => (source(e),{==}),e => (target(e),{==}))

def vertices() -> Image.Code<Vertex,Nat,Nat>:
  Image.Code{Fn.Code{vertex_ref},Fn.identity(Nat),Fn.Code{n => Vertex{False{},n}}}

def edges() -> Image.Code<Edge,Old.Edge,Old.Edge>:
  Image.Code{Fn.Code{edge_ref},Fn.identity(Old.Edge),Fn.Code{e => Edge{False{},e}}}

def vertices_valid() -> Image.Valid<Vertex,Nat,Nat,Fn.Code{vertex_ref},vertices()>:
  Image.Valid{x => y => Image.Images{vertex_ref(x),vertex_ref(y),{==},{==}},Fn.realize_identity(Nat),n => (Vertex{False{},n},{==}),
    x => y => Image.Factors{{==},{==}},x => y => h => h,n => {==}}

def edges_valid() -> Image.Valid<Edge,Old.Edge,Old.Edge,Fn.Code{edge_ref},edges()>:
  Image.Valid{x => y => Image.Images{edge_ref(x),edge_ref(y),{==},{==}},Fn.realize_identity(Old.Edge),e => (Edge{False{},e},{==}),
    x => y => Image.Factors{{==},{==}},x => y => h => h,e => {==}}

def source_respects(+x: Edge,+y: Edge,h: Image.Same(Edge,Old.Edge,Fn.Code{edge_ref},x,y)) -> Image.Same(Vertex,Nat,Fn.Code{vertex_ref},source(x),source(y)):
  match x y:
    case Edge{a,x} Edge{b,y}: Equal.cong(Old.Edge,Nat,Old.source,x,y,h)

def target_respects(+x: Edge,+y: Edge,h: Image.Same(Edge,Old.Edge,Fn.Code{edge_ref},x,y)) -> Image.Same(Vertex,Nat,Fn.Code{vertex_ref},target(x),target(y)):
  match x y:
    case Edge{a,x} Edge{b,y}: Equal.cong(Old.Edge,Nat,Old.target,x,y,h)

def incidence() -> Used.Incidence(Vertex,Edge,Nat,Old.Edge,original(),Fn.Code{vertex_ref},Fn.Code{edge_ref}):
  (source_respects,target_respects)

def graph_inputs() -> Used.Inputs<Vertex,Edge,Nat,Old.Edge,Nat,Old.Edge,original(),Fn.Code{vertex_ref},Fn.Code{edge_ref},vertices(),edges()>:
  Used.Inputs{vertices_valid(),vertices_valid(),vertices_valid(),edges_valid(),
    (x => y => Image.Images{source(x),source(y),{==},{==}},x => y => Image.Images{target(x),target(y),{==},{==}}),incidence()}

def used() -> Graph.Shape<Nat,Old.Edge>:
  Used.shape(Vertex,Edge,Nat,Old.Edge,Nat,Old.Edge,original(),vertices(),edges())

def label() -> Graph.Code<Vertex,Edge,Nat,Old.Edge>:
  Used.label(Vertex,Edge,Nat,Old.Edge,Nat,Old.Edge,vertices(),edges())

def label_valid() -> Graph.Valid(Vertex,Edge,Nat,Old.Edge,original(),used(),label()):
  Used.label_valid(Vertex,Edge,Nat,Old.Edge,Nat,Old.Edge,original(),Fn.Code{vertex_ref},Fn.Code{edge_ref},vertices(),edges(),graph_inputs())

def used_valid() -> Graph.ShapeValid(Nat,Old.Edge,used()):
  Used.shape_valid(Vertex,Edge,Nat,Old.Edge,Nat,Old.Edge,original(),vertices(),edges(),original_valid(),
    e => (Edge{False{},e},{==}),e => (Edge{False{},e},{==}),v => (vertex_ref(v),{==}),v => (vertex_ref(v),{==}))

# Both variants are ordinary valid user names. This parameter enables a typed
# mutation of the actual returned metadata while retaining canonical predefined names.
def user_name(flavor: Bool) -> Name.Name:
  match flavor:
    case False{}: Old.node_name()
    case True{}: Name.Name{"Other",{==}}

def class_name(flavor: Bool,n: Nat) -> Name.Name:
  match n:
    case 0n: Old.unit_name()
    case 1n+p: user_name(flavor)

def metadata(+flavor: Bool) -> Metadata.Code<Vertex,Edge,Unit>:
  Metadata.Code{Fn.Code{v => class_name(flavor,vertex_ref(v))},Fn.Code{e => Old.map_name(edge_ref(e))},
    Fn.Code{v => Old.predefined(vertex_ref(v))},Fn.Code{e => Old.mode(edge_ref(e))}}

def descended(+flavor: Bool) -> Metadata.Code<Nat,Old.Edge,Unit>:
  Descend.descend(Vertex,Edge,Nat,Old.Edge,Nat,Old.Edge,Unit,vertices(),edges(),metadata(flavor))

def compatible(+flavor: Bool) -> Descend.Compatible<Vertex,Edge,Nat,Old.Edge,Unit,Fn.Code{vertex_ref},Fn.Code{edge_ref},metadata(flavor)>:
  Descend.Compatible{
    x => y => h => Equal.cong(Nat,String,n => Name.text(class_name(flavor,n)),vertex_ref(x),vertex_ref(y),h),
    x => y => h => Equal.cong(Old.Edge,String,e => Name.text(Old.map_name(e)),edge_ref(x),edge_ref(y),h),
    x => y => h => Equal.cong(Nat,Metadata.Annotation<Unit>,Old.predefined,vertex_ref(x),vertex_ref(y),h),
    x => y => h => Equal.cong(Old.Edge,Metadata.Mode,Old.mode,edge_ref(x),edge_ref(y),h)}

def metadata_inputs() -> Descend.Inputs<Vertex,Edge,Nat,Old.Edge,Nat,Old.Edge,Fn.Code{vertex_ref},Fn.Code{edge_ref},vertices(),edges()>:
  Descend.Inputs{vertices_valid(),edges_valid(),vertices_valid(),edges_valid()}

def labels(+flavor: Bool) -> Descend.Labels<Vertex,Edge,Nat,Old.Edge,Nat,Old.Edge,Unit,vertices(),edges(),metadata(flavor)>:
  Descend.labeling(Vertex,Edge,Nat,Old.Edge,Nat,Old.Edge,Unit,Fn.Code{vertex_ref},Fn.Code{edge_ref},vertices(),edges(),metadata(flavor),metadata_inputs(),compatible(flavor))

def class_labels_from(+flavor: Bool, labels: Descend.Labels<Vertex,Edge,Nat,Old.Edge,Nat,Old.Edge,Unit,vertices(),edges(),metadata(flavor)>) -> Value.Preserved(Vertex,Nat,Name.Name,String,Image.label(Vertex,Nat,Nat,vertices()),
    Metadata.class_names(Vertex,Edge,Unit,metadata(flavor)),Metadata.class_names(Nat,Old.Edge,Unit,descended(flavor)),Descend.text()):
  match labels:
    case Descend.Labels{classes,maps,predefined,modes}: classes

# [proof->req~formalcd-referent-descent~1]
def class_labels(+flavor: Bool) -> Value.Preserved(Vertex,Nat,Name.Name,String,Image.label(Vertex,Nat,Nat,vertices()),
    Metadata.class_names(Vertex,Edge,Unit,metadata(flavor)),Metadata.class_names(Nat,Old.Edge,Unit,descended(flavor)),Descend.text()):
  class_labels_from(flavor,labels(flavor))

def canonical_name(+flavor: Bool,+n: Nat,+i: Unit,h: {Old.predefined(n) == Metadata.Predefined{i} : Metadata.Annotation<Unit>}) -> Name.Same(class_name(flavor,n),Old.unit_name()):
  match n:
    case 0n: {==}
    case 1n+p: Logic.absurd(Name.Same(user_name(flavor),Old.unit_name()),Old.no_some(Unit,i,h))

def unreserved_name(+flavor: Bool,+n: Nat,h: {Old.predefined(n) == Metadata.NoPredefined{} : Metadata.Annotation<Unit>},+i: Unit,
                    eq: Name.Same(Old.unit_name(),class_name(flavor,n))) -> Empty:
  match flavor:
    case False{}:
      match n:
        case 0n: Old.some_no(Unit,Unit{},h)
        case 1n+p: Old.unreserved(1n+p,h,i,eq)
    case True{}:
      match n:
        case 0n: Old.some_no(Unit,Unit{},h)
        case 1n+p: Logic.false_true(Equal.sym(Bool,True{},False{},Equal.cong(String,Bool,String.eq("Unit"),"Unit","Other",eq)))

# [proof->req~formalcd-referent-descent~1]
def source_naming(+flavor: Bool) -> Naming.SourceNaming<Vertex,Edge,Nat,Unit,Fn.Code{vertex_ref},Old.registry(),metadata(flavor)>:
  Naming.SourceNaming{
    v => i => h => canonical_name(flavor,vertex_ref(v),i,h),
    v => h => i => eq => unreserved_name(flavor,vertex_ref(v),h,i,eq),
    v => w => i => hv => hw => Old.unique(vertex_ref(v),vertex_ref(w),i,hv,hw),
    e => h => Old.inclusion_name(edge_ref(e),h)}

def naming_inputs() -> Naming.Inputs<Vertex,Edge,Nat,Old.Edge,Nat,Old.Edge,Fn.Code{vertex_ref},Fn.Code{edge_ref},vertices(),edges()>:
  Naming.Inputs{vertices_valid(),vertices_valid(),vertices_valid(),vertices_valid(),vertices_valid(),edges_valid()}

# [proof->req~formalcd-referent-descent~1]
def target_naming(+flavor: Bool) -> Metadata.Naming<Nat,Old.Edge,Unit,Old.registry(),descended(flavor)>:
  Naming.descend(Vertex,Edge,Nat,Old.Edge,Nat,Old.Edge,Unit,Fn.Code{vertex_ref},Fn.Code{edge_ref},vertices(),edges(),Old.registry(),metadata(flavor),naming_inputs(),source_naming(flavor))

type Chosen is Data:
  Chosen{+copy: Bool,+which: Bool}

def Indices(p: Symbol.Symbol) -> Data:
  match p:
    case Symbol.Inclusion{}: Chosen
    case Symbol.SetValued{}: Chosen
    case Symbol.Total{}: Bool
    case Symbol.Inverse{}: Empty
    case Symbol.Commutation{}: Empty
    case Symbol.KeyFamily{n}: Empty
    case Symbol.Cover{n}: Empty
    case Symbol.Disjoint{n}: Empty
    case Symbol.SingleValued{}: Empty
    case Symbol.TargetMultiplicity{r}: Empty
    case Symbol.SourceMultiplicity{r}: Empty

def inclusion_edge(copy: Bool,which: Bool) -> Edge:
  match which:
    case False{}: Edge{copy,Old.FirstInclusion{}}
    case True{}: Edge{copy,Old.SecondInclusion{}}

def ordinary_edge(copy: Bool,which: Bool) -> Edge:
  match which:
    case False{}: Edge{copy,Old.OrdinaryArrow{}}
    case True{}: Edge{copy,Old.AuthoredBag{}}

def unary_vertex(edge: Edge,x: Arity.Unary) -> Vertex:
  match x:
    case Arity.Source{}: source(edge)
    case Arity.Target{}: target(edge)

def bank_vertices(p: Symbol.Symbol,i: Indices(p),x: Arity.vertices(p)) -> Vertex:
  match p:
    case Symbol.Inclusion{}:
      match i:
        case Chosen{copy,which}: unary_vertex(inclusion_edge(copy,which),x)
    case Symbol.SetValued{}:
      match i:
        case Chosen{copy,which}: unary_vertex(ordinary_edge(copy,which),x)
    case Symbol.Total{}: unary_vertex(Edge{i,Old.OrdinaryArrow{}},x)
    case Symbol.Inverse{}: Logic.absurd(Vertex,i)
    case Symbol.Commutation{}: Logic.absurd(Vertex,i)
    case Symbol.KeyFamily{n}: Logic.absurd(Vertex,i)
    case Symbol.Cover{n}: Logic.absurd(Vertex,i)
    case Symbol.Disjoint{n}: Logic.absurd(Vertex,i)
    case Symbol.SingleValued{}: Logic.absurd(Vertex,i)
    case Symbol.TargetMultiplicity{r}: Logic.absurd(Vertex,i)
    case Symbol.SourceMultiplicity{r}: Logic.absurd(Vertex,i)

def bank_edges(p: Symbol.Symbol,i: Indices(p),x: Arity.edges(p)) -> Edge:
  match p:
    case Symbol.Inclusion{}:
      match i:
        case Chosen{copy,which}: inclusion_edge(copy,which)
    case Symbol.SetValued{}:
      match i:
        case Chosen{copy,which}: ordinary_edge(copy,which)
    case Symbol.Total{}: Edge{i,Old.OrdinaryArrow{}}
    case Symbol.Inverse{}: Logic.absurd(Edge,i)
    case Symbol.Commutation{}: Logic.absurd(Edge,i)
    case Symbol.KeyFamily{n}: Logic.absurd(Edge,i)
    case Symbol.Cover{n}: Logic.absurd(Edge,i)
    case Symbol.Disjoint{n}: Logic.absurd(Edge,i)
    case Symbol.SingleValued{}: Logic.absurd(Edge,i)
    case Symbol.TargetMultiplicity{r}: Logic.absurd(Edge,i)
    case Symbol.SourceMultiplicity{r}: Logic.absurd(Edge,i)

def bank() -> Bank.Code<Symbol.Symbol,Arity.vertices,Arity.edges,Vertex,Edge,Indices>:
  Bank.Code{bank_vertices,bank_edges}

def bank_valid(+p: Symbol.Symbol,+i: Indices(p)) -> Graph.Valid(Arity.vertices(p),Arity.edges(p),Vertex,Edge,Arity.shape(p),original(),Bank.binding(Symbol.Symbol,Arity.vertices,Arity.edges,Vertex,Edge,Indices,bank(),p,i)):
  match p:
    case Symbol.Inclusion{}:
      match i:
        case Chosen{copy,which}:
          (x => (unary_vertex(inclusion_edge(copy,which),x),{==}),x => (inclusion_edge(copy,which),({==},({==},{==}))))
    case Symbol.SetValued{}:
      match i:
        case Chosen{copy,which}:
          (x => (unary_vertex(ordinary_edge(copy,which),x),{==}),x => (ordinary_edge(copy,which),({==},({==},{==}))))
    case Symbol.Total{}:
      (x => (unary_vertex(Edge{i,Old.OrdinaryArrow{}},x),{==}),x => (Edge{i,Old.OrdinaryArrow{}},({==},({==},{==}))))
    case Symbol.Inverse{}: Logic.absurd(Graph.Valid(Arity.vertices(Symbol.Inverse{}),Arity.edges(Symbol.Inverse{}),Vertex,Edge,Arity.shape(Symbol.Inverse{}),original(),Bank.binding(Symbol.Symbol,Arity.vertices,Arity.edges,Vertex,Edge,Indices,bank(),Symbol.Inverse{},i)),i)
    case Symbol.Commutation{}: Logic.absurd(Graph.Valid(Arity.vertices(Symbol.Commutation{}),Arity.edges(Symbol.Commutation{}),Vertex,Edge,Arity.shape(Symbol.Commutation{}),original(),Bank.binding(Symbol.Symbol,Arity.vertices,Arity.edges,Vertex,Edge,Indices,bank(),Symbol.Commutation{},i)),i)
    case Symbol.KeyFamily{n}: Logic.absurd(Graph.Valid(Arity.vertices(Symbol.KeyFamily{n}),Arity.edges(Symbol.KeyFamily{n}),Vertex,Edge,Arity.shape(Symbol.KeyFamily{n}),original(),Bank.binding(Symbol.Symbol,Arity.vertices,Arity.edges,Vertex,Edge,Indices,bank(),Symbol.KeyFamily{n},i)),i)
    case Symbol.Cover{n}: Logic.absurd(Graph.Valid(Arity.vertices(Symbol.Cover{n}),Arity.edges(Symbol.Cover{n}),Vertex,Edge,Arity.shape(Symbol.Cover{n}),original(),Bank.binding(Symbol.Symbol,Arity.vertices,Arity.edges,Vertex,Edge,Indices,bank(),Symbol.Cover{n},i)),i)
    case Symbol.Disjoint{n}: Logic.absurd(Graph.Valid(Arity.vertices(Symbol.Disjoint{n}),Arity.edges(Symbol.Disjoint{n}),Vertex,Edge,Arity.shape(Symbol.Disjoint{n}),original(),Bank.binding(Symbol.Symbol,Arity.vertices,Arity.edges,Vertex,Edge,Indices,bank(),Symbol.Disjoint{n},i)),i)
    case Symbol.SingleValued{}: Logic.absurd(Graph.Valid(Arity.vertices(Symbol.SingleValued{}),Arity.edges(Symbol.SingleValued{}),Vertex,Edge,Arity.shape(Symbol.SingleValued{}),original(),Bank.binding(Symbol.Symbol,Arity.vertices,Arity.edges,Vertex,Edge,Indices,bank(),Symbol.SingleValued{},i)),i)
    case Symbol.TargetMultiplicity{r}: Logic.absurd(Graph.Valid(Arity.vertices(Symbol.TargetMultiplicity{r}),Arity.edges(Symbol.TargetMultiplicity{r}),Vertex,Edge,Arity.shape(Symbol.TargetMultiplicity{r}),original(),Bank.binding(Symbol.Symbol,Arity.vertices,Arity.edges,Vertex,Edge,Indices,bank(),Symbol.TargetMultiplicity{r},i)),i)
    case Symbol.SourceMultiplicity{r}: Logic.absurd(Graph.Valid(Arity.vertices(Symbol.SourceMultiplicity{r}),Arity.edges(Symbol.SourceMultiplicity{r}),Vertex,Edge,Arity.shape(Symbol.SourceMultiplicity{r}),original(),Bank.binding(Symbol.Symbol,Arity.vertices,Arity.edges,Vertex,Edge,Indices,bank(),Symbol.SourceMultiplicity{r},i)),i)

def vertex_same(+edge: Edge,+x: Arity.Unary) -> {unary_vertex(edge,x) == Unary.endpoint(Vertex,Edge,source,target,edge,x) : Vertex}:
  match x:
    case Arity.Source{}: {==}
    case Arity.Target{}: {==}

def binding_same(+edge: Edge) -> Graph.Same(Arity.Unary,Unit,Vertex,Edge,
    Graph.Code{Fn.Code{x => unary_vertex(edge,x)},Fn.Code{x => edge}},Unary.binding(Vertex,Edge,original(),edge)):
  (x => vertex_same(edge,x),x => {==})

def inclusion_member(+e: Edge,h: {Old.mode(edge_ref(e)) == Metadata.Inclusion{} : Metadata.Mode}) ->
    Bank.Member(Symbol.Symbol,Arity.vertices,Arity.edges,Vertex,Edge,Indices,bank(),Symbol.Inclusion{},
      Unary.inclusion(Symbol.Symbol,Arity.vertices,Arity.edges,Builtins.include,Vertex,Edge,Builtins.code(),original(),e)):
  match e:
    case Edge{copy,kind}:
      match kind:
        case Old.FirstInclusion{}: (Chosen{copy,False{}},binding_same(Edge{copy,Old.FirstInclusion{}}))
        case Old.SecondInclusion{}: (Chosen{copy,True{}},binding_same(Edge{copy,Old.SecondInclusion{}}))
        case Old.OrdinaryArrow{}: Logic.absurd(Bank.Member(Symbol.Symbol,Arity.vertices,Arity.edges,Vertex,Edge,Indices,bank(),Symbol.Inclusion{},Unary.binding(Vertex,Edge,original(),e)),Old.not_inclusion(Metadata.Ordinary{},{==},h))
        case Old.BagArrow{}: Logic.absurd(Bank.Member(Symbol.Symbol,Arity.vertices,Arity.edges,Vertex,Edge,Indices,bank(),Symbol.Inclusion{},Unary.binding(Vertex,Edge,original(),e)),Old.not_inclusion(Metadata.Bag{},{==},h))
        case Old.AuthoredBag{}: Logic.absurd(Bank.Member(Symbol.Symbol,Arity.vertices,Arity.edges,Vertex,Edge,Indices,bank(),Symbol.Inclusion{},Unary.binding(Vertex,Edge,original(),e)),Old.not_inclusion(Metadata.Bag{},{==},h))

def ordinary_member(+e: Edge,h: {Old.mode(edge_ref(e)) == Metadata.Ordinary{} : Metadata.Mode}) ->
    Bank.Member(Symbol.Symbol,Arity.vertices,Arity.edges,Vertex,Edge,Indices,bank(),Symbol.SetValued{},
      Unary.set_valued(Symbol.Symbol,Arity.vertices,Arity.edges,Builtins.include,Vertex,Edge,Builtins.code(),original(),e)):
  match e:
    case Edge{copy,kind}:
      match kind:
        case Old.FirstInclusion{}: Logic.absurd(Bank.Member(Symbol.Symbol,Arity.vertices,Arity.edges,Vertex,Edge,Indices,bank(),Symbol.SetValued{},Unary.binding(Vertex,Edge,original(),e)),Old.not_ordinary(Metadata.Inclusion{},{==},h))
        case Old.SecondInclusion{}: Logic.absurd(Bank.Member(Symbol.Symbol,Arity.vertices,Arity.edges,Vertex,Edge,Indices,bank(),Symbol.SetValued{},Unary.binding(Vertex,Edge,original(),e)),Old.not_ordinary(Metadata.Inclusion{},{==},h))
        case Old.OrdinaryArrow{}: (Chosen{copy,False{}},binding_same(Edge{copy,Old.OrdinaryArrow{}}))
        case Old.BagArrow{}: Logic.absurd(Bank.Member(Symbol.Symbol,Arity.vertices,Arity.edges,Vertex,Edge,Indices,bank(),Symbol.SetValued{},Unary.binding(Vertex,Edge,original(),e)),Old.not_ordinary(Metadata.Bag{},{==},h))
        case Old.AuthoredBag{}: Logic.absurd(Bank.Member(Symbol.Symbol,Arity.vertices,Arity.edges,Vertex,Edge,Indices,bank(),Symbol.SetValued{},Unary.binding(Vertex,Edge,original(),e)),Old.not_ordinary(Metadata.Bag{},{==},h))

# Required defaults already occur in the original bank under each role copy.
# [proof->req~formalcd-referent-descent~1]
def source_defaults(+flavor: Bool) -> Raw.Defaults<Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Vertex,Edge,Unit,Builtins.code(),original(),
    Bank.Member(Symbol.Symbol,Arity.vertices,Arity.edges,Vertex,Edge,Indices,bank()),metadata(flavor)>:
  Raw.Defaults{
    e => h => (Unary.inclusion_valid(Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Vertex,Edge,Builtins.code(),original(),e,Builtins.at(Symbol.Inclusion{}),original_valid()),inclusion_member(e,h)),
    e => h => (Unary.set_valued_valid(Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Vertex,Edge,Builtins.code(),original(),e,Builtins.at(Symbol.SetValued{}),original_valid()),ordinary_member(e,h))}

def translated_bank() -> Bank.Code<Symbol.Symbol,Arity.vertices,Arity.edges,Nat,Old.Edge,Indices>:
  Bank.translate(Symbol.Symbol,Arity.vertices,Arity.edges,Vertex,Edge,Nat,Old.Edge,Indices,bank(),label())

def translated_valid() -> Bank.Valid(Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Nat,Old.Edge,Indices,used(),translated_bank()):
  Bank.translate_valid(Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Vertex,Edge,Nat,Old.Edge,Indices,original(),used(),bank(),label(),Arity.signature(),bank_valid,label_valid())

def default_inputs() -> Defaults.Inputs<Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Vertex,Edge,Nat,Old.Edge,Nat,Old.Edge,Builtins.code(),original(),Fn.Code{edge_ref},vertices(),edges()>:
  Defaults.Inputs{edges_valid(),edges_valid(),Builtins.at(Symbol.Inclusion{}),Builtins.at(Symbol.Inclusion{}),Builtins.at(Symbol.SetValued{}),Builtins.at(Symbol.SetValued{}),used_valid(),used_valid(),label_valid(),label_valid()}

# [proof->req~formalcd-referent-descent~1]
def target_defaults(+flavor: Bool) -> Raw.Defaults<Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Nat,Old.Edge,Unit,Builtins.code(),used(),
    Bank.Member(Symbol.Symbol,Arity.vertices,Arity.edges,Nat,Old.Edge,Indices,translated_bank()),descended(flavor)>:
  Defaults.descend(Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Vertex,Edge,Nat,Old.Edge,Nat,Old.Edge,Indices,Unit,
    Builtins.code(),original(),metadata(flavor),Fn.Code{edge_ref},vertices(),edges(),bank(),default_inputs(),source_defaults(flavor))

# The actual supported target contains exactly the translated bank.
# [proof->req~formalcd-referent-descent~1]
def target_diagram(+flavor: Bool) -> Supported.CD<Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Nat,Old.Edge,Unit,Old.registry(),Builtins.code()>:
  Result.build(Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Vertex,Edge,Nat,Old.Edge,Nat,Old.Edge,Indices,Unit,
    Builtins.code(),Old.registry(),original(),metadata(flavor),Fn.Code{vertex_ref},Fn.Code{edge_ref},vertices(),edges(),bank(),
    Builtins.valid(),Arity.signature(),bank_valid,graph_inputs(),used_valid(),compatible(flavor),naming_inputs(),source_naming(flavor),default_inputs(),source_defaults(flavor))

def returned_metadata(result: Supported.CD<Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Nat,Old.Edge,Unit,Old.registry(),Builtins.code()>) -> Metadata.Code<Nat,Old.Edge,Unit>:
  match result:
    case Supported.Supported{vocabulary,Raw.CD{Raw.Raw{object,metadata},well_formed}}: metadata

def actual_metadata(+flavor: Bool) -> Metadata.Code<Nat,Old.Edge,Unit>:
  returned_metadata(target_diagram(flavor))

# [proof->req~formalcd-referent-descent~1]
def actual_labels(+flavor: Bool) -> Value.Preserved(Vertex,Nat,Name.Name,String,Image.label(Vertex,Nat,Nat,vertices()),
    Metadata.class_names(Vertex,Edge,Unit,metadata(flavor)),Metadata.class_names(Nat,Old.Edge,Unit,actual_metadata(flavor)),Descend.text()):
  class_labels(flavor)

def actual_live(+flavor: Bool) -> Metadata.Live(Nat,Old.Edge,Unit,actual_metadata(flavor)):
  ((n => (class_name(flavor,n),{==}),e => (Old.map_name(e),{==})),(n => (Old.predefined(n),{==}),e => (Old.mode(e),{==})))

# Merging duplicate predefined occurrences is valid. Raw source identity
# uniqueness would wrongly reject these distinct original role occurrences.
def vertex_copy(v: Vertex) -> Bool:
  match v:
    case Vertex{copy,identity}: copy

# [proof->req~formalcd-referent-descent~1]
def source_occurrence_unique_rejected(naming: Metadata.Naming<Vertex,Edge,Unit,Old.registry(),metadata(False{})>) -> Empty:
  match naming:
    case Metadata.Naming{canonical,user,unique,inclusion}:
      Logic.false_true(Equal.cong(Vertex,Bool,vertex_copy,Vertex{False{},0n},Vertex{True{},0n},unique(Vertex{False{},0n},Vertex{True{},0n},Unit{},{==},{==})))

def selected_copies() -> (Metadata.PredefinedAt(Vertex,Edge,Unit,metadata(False{}),Vertex{False{},0n},Unit{}) & Metadata.PredefinedAt(Vertex,Edge,Unit,metadata(False{}),Vertex{True{},0n},Unit{})):
  ({==},{==})

def merged_referents() -> Image.Same(Vertex,Nat,Fn.Code{vertex_ref},Vertex{False{},0n},Vertex{True{},0n}):
  {==}

def parallel_distinct(h: {Old.OrdinaryArrow{} == Old.BagArrow{} : Old.Edge}) -> Empty:
  Logic.false_true(Equal.cong(Old.Edge,Bool,Old.is_bag_arrow,Old.OrdinaryArrow{},Old.BagArrow{},h))

# Actual complete original bindings are both present even when gluing identifies them.
def repeated_declarations(+copy: Bool) -> Diagram.Declared(Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Nat,Old.Edge,used(),
    Bank.Member(Symbol.Symbol,Arity.vertices,Arity.edges,Nat,Old.Edge,Indices,translated_bank()),Symbol.Inclusion{},
    Bank.binding(Symbol.Symbol,Arity.vertices,Arity.edges,Nat,Old.Edge,Indices,translated_bank(),Symbol.Inclusion{},Chosen{copy,False{}})):
  Bank.declared(Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Nat,Old.Edge,Indices,used(),translated_bank(),translated_valid(),Symbol.Inclusion{},Chosen{copy,False{}})

def repeated_vertex(+x: Arity.Unary) -> {vertex_ref(unary_vertex(Edge{False{},Old.FirstInclusion{}},x)) == vertex_ref(unary_vertex(Edge{True{},Old.FirstInclusion{}},x)) : Nat}:
  match x:
    case Arity.Source{}: {==}
    case Arity.Target{}: {==}

def repeated_binding() -> Graph.Same(Arity.Unary,Unit,Nat,Old.Edge,
    Bank.binding(Symbol.Symbol,Arity.vertices,Arity.edges,Nat,Old.Edge,Indices,translated_bank(),Symbol.Inclusion{},Chosen{False{},False{}}),
    Bank.binding(Symbol.Symbol,Arity.vertices,Arity.edges,Nat,Old.Edge,Indices,translated_bank(),Symbol.Inclusion{},Chosen{True{},False{}})):
  (repeated_vertex,x => {==})

def authored_bag() -> Diagram.Declared(Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Nat,Old.Edge,used(),
    Bank.Member(Symbol.Symbol,Arity.vertices,Arity.edges,Nat,Old.Edge,Indices,translated_bank()),Symbol.SetValued{},
    Bank.binding(Symbol.Symbol,Arity.vertices,Arity.edges,Nat,Old.Edge,Indices,translated_bank(),Symbol.SetValued{},Chosen{False{},True{}})):
  Bank.declared(Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Nat,Old.Edge,Indices,used(),translated_bank(),translated_valid(),Symbol.SetValued{},Chosen{False{},True{}})

def no_bag_edge(+copy: Bool,+which: Bool,h: {edge_ref(ordinary_edge(copy,which)) == Old.BagArrow{} : Old.Edge}) -> Empty:
  match which:
    case False{}: Logic.false_true(Equal.cong(Old.Edge,Bool,Old.is_bag_arrow,Old.OrdinaryArrow{},Old.BagArrow{},h))
    case True{}: Logic.false_true(Equal.cong(Old.Edge,Bool,Old.is_bag_arrow,Old.AuthoredBag{},Old.BagArrow{},h))

# [proof->req~formalcd-referent-descent~1]
def bag_no_default(member: Bank.Member(Symbol.Symbol,Arity.vertices,Arity.edges,Nat,Old.Edge,Indices,translated_bank(),Symbol.SetValued{},Unary.binding(Nat,Old.Edge,used(),Old.BagArrow{}))) -> Empty:
  match member:
    case (Chosen{copy,which},(vertices,edges)): no_bag_edge(copy,which,edges(Unit{}))

def conflict_name(v: Vertex) -> Name.Name:
  match v:
    case Vertex{copy,n}: class_name(copy,n)

def conflicting() -> Metadata.Code<Vertex,Edge,Unit>:
  Metadata.Code{Fn.Code{conflict_name},Fn.Code{e => Old.map_name(edge_ref(e))},Fn.Code{v => Old.predefined(vertex_ref(v))},Fn.Code{e => Old.mode(edge_ref(e))}}

# [proof->req~formalcd-referent-descent~1]
def conflicting_names_rejected(h: Descend.Compatible<Vertex,Edge,Nat,Old.Edge,Unit,Fn.Code{vertex_ref},Fn.Code{edge_ref},conflicting()>) -> Empty:
  match h:
    case Descend.Compatible{classes,maps,predefined,modes}:
      Logic.false_true(Equal.sym(Bool,True{},False{},Equal.cong(String,Bool,String.eq("Node"),"Node","Other",classes(Vertex{False{},1n},Vertex{True{},1n},{==}))))

def conflict_mode(e: Edge) -> Metadata.Mode:
  match e:
    case Edge{copy,kind}:
      match copy:
        case False{}: Old.mode(kind)
        case True{}: Metadata.Bag{}

def conflicting_modes() -> Metadata.Code<Vertex,Edge,Unit>:
  Metadata.Code{Fn.Code{v => class_name(False{},vertex_ref(v))},Fn.Code{e => Old.map_name(edge_ref(e))},Fn.Code{v => Old.predefined(vertex_ref(v))},Fn.Code{conflict_mode}}

# [proof->req~formalcd-referent-descent~1]
def conflicting_modes_rejected(h: Descend.Compatible<Vertex,Edge,Nat,Old.Edge,Unit,Fn.Code{vertex_ref},Fn.Code{edge_ref},conflicting_modes()>) -> Empty:
  match h:
    case Descend.Compatible{classes,maps,predefined,modes}:
      Logic.false_true(Equal.sym(Bool,True{},False{},Equal.cong(Metadata.Mode,Bool,Old.is_ordinary,Metadata.Ordinary{},Metadata.Bag{},modes(Edge{False{},Old.OrdinaryArrow{}},Edge{True{},Old.OrdinaryArrow{}},{==}))))

def duplicated_predefined() -> Metadata.Code<Vertex,Edge,Unit>:
  Metadata.Code{Fn.Code{v => Old.unit_name()},Fn.Code{e => Old.map_name(edge_ref(e))},Fn.Code{v => Metadata.Predefined{Unit{}}},Fn.Code{e => Old.mode(edge_ref(e))}}

# [proof->req~formalcd-referent-descent~1]
def different_referents_rejected(h: Naming.SourceNaming<Vertex,Edge,Nat,Unit,Fn.Code{vertex_ref},Old.registry(),duplicated_predefined()>) -> Empty:
  match h:
    case Naming.SourceNaming{canonical,user,unique,inclusion}:
      Logic.false_true(Equal.sym(Bool,True{},False{},Equal.cong(Nat,Bool,Old.zero,0n,1n,unique(Vertex{False{},0n},Vertex{False{},1n},Unit{},{==},{==}))))

def Missing(p: Symbol.Symbol) -> Data:
  Empty

def missing_bank() -> Bank.Code<Symbol.Symbol,Arity.vertices,Arity.edges,Vertex,Edge,Missing>:
  Bank.Code{p => i => x => Logic.absurd(Vertex,i),p => i => x => Logic.absurd(Edge,i)}

def missing_member(-p: Symbol.Symbol,-b: Graph.Code<Arity.vertices(p),Arity.edges(p),Vertex,Edge>,
                   dec: Diagram.Declared(Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Vertex,Edge,original(),Bank.Member(Symbol.Symbol,Arity.vertices,Arity.edges,Vertex,Edge,Missing,missing_bank()),p,b)) -> Empty:
  match dec:
    case (valid,(i,same)): i

# [proof->req~formalcd-referent-descent~1]
def missing_ordinary(h: Raw.Defaults<Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Vertex,Edge,Unit,Builtins.code(),original(),
    Bank.Member(Symbol.Symbol,Arity.vertices,Arity.edges,Vertex,Edge,Missing,missing_bank()),metadata(False{})>) -> Empty:
  match h:
    case Raw.Defaults{inclusion,ordinary}:
      missing_member(Symbol.SetValued{},Unary.set_valued(Symbol.Symbol,Arity.vertices,Arity.edges,Builtins.include,Vertex,Edge,Builtins.code(),original(),Edge{False{},Old.OrdinaryArrow{}}),ordinary(Edge{False{},Old.OrdinaryArrow{}},{==}))

# [proof->req~formalcd-referent-descent~1]
def missing_inclusion(h: Raw.Defaults<Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Vertex,Edge,Unit,Builtins.code(),original(),
    Bank.Member(Symbol.Symbol,Arity.vertices,Arity.edges,Vertex,Edge,Missing,missing_bank()),metadata(False{})>) -> Empty:
  match h:
    case Raw.Defaults{inclusion,ordinary}:
      missing_member(Symbol.Inclusion{},Unary.inclusion(Symbol.Symbol,Arity.vertices,Arity.edges,Builtins.include,Vertex,Edge,Builtins.code(),original(),Edge{False{},Old.FirstInclusion{}}),inclusion(Edge{False{},Old.FirstInclusion{}},{==}))

# Observe the complete graph label, including isolated vertices and parallel edges.
def labeled_vertex(+v: Vertex,live: Graph.Valid(Vertex,Edge,Nat,Old.Edge,original(),used(),label())) -> Nat:
  match live:
    case (vertices,edges): Fn.observe(Vertex,Nat,Fn.Code{vertex_ref},v,vertices)

def edge_result(result: Graph.EdgeAt(Vertex,Edge,Nat,Old.Edge,original(),used(),label(),Edge{True{},Old.OrdinaryArrow{}})) -> Nat:
  match result:
    case (e,evidence): Old.edge_index(e)

def labeled_ordinary(live: Graph.Valid(Vertex,Edge,Nat,Old.Edge,original(),used(),label())) -> Nat:
  match live:
    case (vertices,edges): edge_result(edges(Edge{True{},Old.OrdinaryArrow{}}))

# [proof->req~formalcd-referent-descent~1]
def infinite_identity(+n: Nat) -> {labeled_vertex(Vertex{True{},n},label_valid()) == n : Nat}:
  {==}

# These laws inspect the predicate of the actual returned object, not a second bank.
def DeclaredAt(result: Supported.CD<Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Nat,Old.Edge,Unit,Old.registry(),Builtins.code()>,
               -p: Symbol.Symbol,-b: Graph.Code<Arity.vertices(p),Arity.edges(p),Nat,Old.Edge>) -> Type:
  match result:
    case Supported.Supported{supported,Raw.CD{Raw.Raw{Diagram.Object{shape,live,P,respects},metadata},well_formed}}:
      Diagram.Declared(Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Nat,Old.Edge,shape,P,p,b)

# [proof->req~formalcd-referent-descent~1]
def actual_authored_bag(+flavor: Bool) -> DeclaredAt(target_diagram(flavor),Symbol.SetValued{},
    Bank.binding(Symbol.Symbol,Arity.vertices,Arity.edges,Nat,Old.Edge,Indices,translated_bank(),Symbol.SetValued{},Chosen{False{},True{}})):
  authored_bag()

# [proof->req~formalcd-referent-descent~1]
def actual_no_bag_default(+flavor: Bool,dec: DeclaredAt(target_diagram(flavor),Symbol.SetValued{},Unary.binding(Nat,Old.Edge,used(),Old.BagArrow{}))) -> Empty:
  match dec:
    case (valid,member): bag_no_default(member)

def bad_source(e: Edge) -> Vertex:
  match e:
    case Edge{copy,kind}:
      match copy:
        case False{}: Vertex{False{},Old.source(kind)}
        case True{}: Vertex{True{},99n}

def one(n: Nat) -> Bool:
  match n:
    case 0n: False{}
    case 1n+p:
      match p:
        case 0n: True{}
        case 1n+q: False{}

# [proof->req~formalcd-referent-descent~1]
def incidence_conflict(h: Used.Incidence(Vertex,Edge,Nat,Old.Edge,Graph.Shape{Fn.Code{bad_source},Fn.Code{target}},Fn.Code{vertex_ref},Fn.Code{edge_ref})) -> Empty:
  match h:
    case (sources,targets):
      Logic.false_true(Equal.sym(Bool,True{},False{},Equal.cong(Nat,Bool,one,1n,99n,sources(Edge{False{},Old.FirstInclusion{}},Edge{True{},Old.FirstInclusion{}},{==}))))

# The image need not cover the ambient referent carrier.
type Ambient is Data:
  UsedReferent{+value: Nat}
  UnusedReferent{}

def ambient_ref(v: Vertex) -> Ambient:
  UsedReferent{vertex_ref(v)}

def ambient_value(a: Ambient) -> Nat:
  match a:
    case UsedReferent{n}: n
    case UnusedReferent{}: 0n

def has_referent(a: Ambient) -> Bool:
  match a:
    case UsedReferent{n}: True{}
    case UnusedReferent{}: False{}

def ambient_vertices() -> Image.Code<Vertex,Ambient,Nat>:
  Image.Code{Fn.Code{vertex_ref},Fn.Code{n => UsedReferent{n}},Fn.Code{n => Vertex{False{},n}}}

# [proof->req~formalcd-referent-descent~1]
def unused_ambient_valid() -> Image.Valid<Vertex,Ambient,Nat,Fn.Code{ambient_ref},ambient_vertices()>:
  Image.Valid{x => y => Image.Images{vertex_ref(x),vertex_ref(y),{==},{==}},n => (UsedReferent{n},{==}),n => (Vertex{False{},n},{==}),
    x => y => Image.Factors{{==},{==}},x => y => h => Equal.cong(Ambient,Nat,ambient_value,UsedReferent{x},UsedReferent{y},h),n => {==}}

def unused_absent(+v: Vertex,h: {ambient_ref(v) == UnusedReferent{} : Ambient}) -> Empty:
  Logic.false_true(Equal.sym(Bool,True{},False{},Equal.cong(Ambient,Bool,has_referent,ambient_ref(v),UnusedReferent{},h)))
