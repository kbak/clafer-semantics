import Base
import ./Code.bend as Vocabulary
import ./Builtins.bend as Builtins
import ./Candidate.bend as Candidate
import ./Coherence.bend as Coherence
import ./Extension.bend as Extension
import ./Embed.bend as Embed
import ./Formula.bend as Formula
import ./FormulaEquality.bend as FormulaEquality
import ./Meaning.bend as Meaning
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Semantics.bend as Semantics
import ../../DPGraph/semantic/Fixture.bend as Logic

def extra_vertices(p: Unit) -> Data: Unit

def extra_edges(p: Unit) -> Data: Empty

def empty_endpoint(e: Empty) -> Unit:
  match e:

def extra() -> Extension.Extra<Unit,extra_vertices,extra_edges>:
  Extension.Extra{p => empty_endpoint,p => empty_endpoint}

def extra_signature() -> Diagram.Signature<Unit,extra_vertices,extra_edges,Extension.extra_shape(Unit,extra_vertices,extra_edges,extra())>:
  Diagram.Signature{p => (Graph.Shape{Fn.Code{empty_endpoint},Fn.Code{empty_endpoint}},({==},(e => (empty_endpoint(e),{==}),e => (empty_endpoint(e),{==}))))}

def vertices(p: Extension.Symbols(Unit)) -> Data:
  Extension.vertices(Unit,extra_vertices,p)

def edges(p: Extension.Symbols(Unit)) -> Data:
  Extension.edges(Unit,extra_edges,p)

def shape(p: Extension.Symbols(Unit)) -> Graph.Shape<vertices(p),edges(p)>:
  Extension.shape(Unit,extra_vertices,extra_edges,extra(),p)

def flip_vertex(x: Arity.Opposite) -> Arity.Opposite:
  match x:
    case Arity.Left{}: Arity.Right{}
    case Arity.Right{}: Arity.Left{}

def perm_vertex(+enabled: Bool, x: Arity.Opposite) -> Arity.Opposite:
  match enabled:
    case False{}: x
    case True{}: flip_vertex(x)

def perm_edge(+enabled: Bool, x: Bool) -> Bool:
  match enabled:
    case False{}: x
    case True{}: Bool.not(x)

def perm_vertex_inverse(+enabled: Bool, +x: Arity.Opposite) -> {perm_vertex(enabled,perm_vertex(enabled,x)) == x : Arity.Opposite}:
  match enabled x:
    case False{} Arity.Left{}: {==}
    case False{} Arity.Right{}: {==}
    case True{} Arity.Left{}: {==}
    case True{} Arity.Right{}: {==}

def perm_edge_inverse(+enabled: Bool, +x: Bool) -> {perm_edge(enabled,perm_edge(enabled,x)) == x : Bool}:
  match enabled x:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def perm_incidence(+enabled: Bool, +x: Bool) ->
    ({Arity.opposite_source(perm_edge(enabled,x)) == perm_vertex(enabled,Arity.opposite_source(x)) : Arity.Opposite} &
     {Arity.opposite_target(perm_edge(enabled,x)) == perm_vertex(enabled,Arity.opposite_target(x)) : Arity.Opposite}):
  match enabled x:
    case False{} False{}: ({==},{==})
    case False{} True{}: ({==},{==})
    case True{} False{}: ({==},{==})
    case True{} True{}: ({==},{==})

def perm_map(+enabled: Bool) -> Graph.Code<Arity.Opposite,Bool,Arity.Opposite,Bool>:
  Graph.Code{Fn.Code{perm_vertex(enabled)},Fn.Code{perm_edge(enabled)}}

def perm_valid(+enabled: Bool) -> Graph.Valid(Arity.Opposite,Bool,Arity.Opposite,Bool,Arity.opposite(),Arity.opposite(),perm_map(enabled)):
  (x => (perm_vertex(enabled,x),{==}),e => (perm_edge(enabled,e),({==},perm_incidence(enabled,e))))

def perm_inverse(+enabled: Bool) -> Graph.Same(Arity.Opposite,Bool,Arity.Opposite,Bool,
    Graph.compose(Arity.Opposite,Bool,Arity.Opposite,Bool,Arity.Opposite,Bool,perm_map(enabled),perm_map(enabled)),Graph.identity(Arity.Opposite,Bool)):
  (x => perm_vertex_inverse(enabled,x),e => perm_edge_inverse(enabled,e))

def vertex_action(+enabled: Bool, p: Builtin.Symbol, x: Arity.vertices(p)) -> Arity.vertices(p):
  match p:
    case Builtin.Inverse{}: perm_vertex(enabled,x)
    case Builtin.Commutation{}: x
    case Builtin.KeyFamily{n}: x
    case Builtin.Cover{n}: x
    case Builtin.Disjoint{n}: x
    case Builtin.SetValued{}: x
    case Builtin.Total{}: x
    case Builtin.SingleValued{}: x
    case Builtin.Inclusion{}: x
    case Builtin.TargetMultiplicity{r}: x
    case Builtin.SourceMultiplicity{r}: x

def edge_action(+enabled: Bool, p: Builtin.Symbol, x: Arity.edges(p)) -> Arity.edges(p):
  match p:
    case Builtin.Inverse{}: perm_edge(enabled,x)
    case Builtin.Commutation{}: x
    case Builtin.KeyFamily{n}: x
    case Builtin.Cover{n}: x
    case Builtin.Disjoint{n}: x
    case Builtin.SetValued{}: x
    case Builtin.Total{}: x
    case Builtin.SingleValued{}: x
    case Builtin.Inclusion{}: x
    case Builtin.TargetMultiplicity{r}: x
    case Builtin.SourceMultiplicity{r}: x

def code() -> Vocabulary.Code<Extension.Symbols(Unit),Extension.vertices(Unit,extra_vertices),Extension.edges(Unit,extra_edges),Extension.include(Unit)>:
  Vocabulary.Code{vertex_action(Candidate.relabel()),edge_action(Candidate.relabel()),vertex_action(Candidate.relabel()),edge_action(Candidate.relabel())}

# Both permutations are certified; the fixed observation law selects the intended one.
# [proof->req~formalcd-signature-extension~1]
def at(+p: Builtin.Symbol) -> Vocabulary.At<Extension.Symbols(Unit),Extension.vertices(Unit,extra_vertices),Extension.edges(Unit,extra_edges),shape,Extension.include(Unit),code(),p>:
  match p:
    case Builtin.Inverse{}:
      Vocabulary.At{(Arity.opposite(),({==},Arity.opposite_valid())),perm_valid(Candidate.relabel()),perm_valid(Candidate.relabel()),perm_inverse(Candidate.relabel()),perm_inverse(Candidate.relabel())}
    case Builtin.Commutation{}:
      Vocabulary.At{(Arity.shape(Builtin.Commutation{}),({==},Arity.shape_valid(Builtin.Commutation{}))),
        Graph.valid_identity(Arity.vertices(Builtin.Commutation{}),Arity.edges(Builtin.Commutation{}),Arity.shape(Builtin.Commutation{})),
        Graph.valid_identity(Arity.vertices(Builtin.Commutation{}),Arity.edges(Builtin.Commutation{}),Arity.shape(Builtin.Commutation{})),
        Graph.identity_left(Arity.vertices(Builtin.Commutation{}),Arity.edges(Builtin.Commutation{}),Arity.vertices(Builtin.Commutation{}),Arity.edges(Builtin.Commutation{}),Graph.identity(Arity.vertices(Builtin.Commutation{}),Arity.edges(Builtin.Commutation{}))),
        Graph.identity_left(Arity.vertices(Builtin.Commutation{}),Arity.edges(Builtin.Commutation{}),Arity.vertices(Builtin.Commutation{}),Arity.edges(Builtin.Commutation{}),Graph.identity(Arity.vertices(Builtin.Commutation{}),Arity.edges(Builtin.Commutation{})))}
    case Builtin.KeyFamily{n}:
      Vocabulary.At{(Arity.shape(Builtin.KeyFamily{n}),({==},Arity.shape_valid(Builtin.KeyFamily{n}))),
        Graph.valid_identity(Arity.vertices(Builtin.KeyFamily{n}),Arity.edges(Builtin.KeyFamily{n}),Arity.shape(Builtin.KeyFamily{n})),
        Graph.valid_identity(Arity.vertices(Builtin.KeyFamily{n}),Arity.edges(Builtin.KeyFamily{n}),Arity.shape(Builtin.KeyFamily{n})),
        Graph.identity_left(Arity.vertices(Builtin.KeyFamily{n}),Arity.edges(Builtin.KeyFamily{n}),Arity.vertices(Builtin.KeyFamily{n}),Arity.edges(Builtin.KeyFamily{n}),Graph.identity(Arity.vertices(Builtin.KeyFamily{n}),Arity.edges(Builtin.KeyFamily{n}))),
        Graph.identity_left(Arity.vertices(Builtin.KeyFamily{n}),Arity.edges(Builtin.KeyFamily{n}),Arity.vertices(Builtin.KeyFamily{n}),Arity.edges(Builtin.KeyFamily{n}),Graph.identity(Arity.vertices(Builtin.KeyFamily{n}),Arity.edges(Builtin.KeyFamily{n})))}
    case Builtin.Cover{n}:
      Vocabulary.At{(Arity.shape(Builtin.Cover{n}),({==},Arity.shape_valid(Builtin.Cover{n}))),
        Graph.valid_identity(Arity.vertices(Builtin.Cover{n}),Arity.edges(Builtin.Cover{n}),Arity.shape(Builtin.Cover{n})),
        Graph.valid_identity(Arity.vertices(Builtin.Cover{n}),Arity.edges(Builtin.Cover{n}),Arity.shape(Builtin.Cover{n})),
        Graph.identity_left(Arity.vertices(Builtin.Cover{n}),Arity.edges(Builtin.Cover{n}),Arity.vertices(Builtin.Cover{n}),Arity.edges(Builtin.Cover{n}),Graph.identity(Arity.vertices(Builtin.Cover{n}),Arity.edges(Builtin.Cover{n}))),
        Graph.identity_left(Arity.vertices(Builtin.Cover{n}),Arity.edges(Builtin.Cover{n}),Arity.vertices(Builtin.Cover{n}),Arity.edges(Builtin.Cover{n}),Graph.identity(Arity.vertices(Builtin.Cover{n}),Arity.edges(Builtin.Cover{n})))}
    case Builtin.Disjoint{n}:
      Vocabulary.At{(Arity.shape(Builtin.Disjoint{n}),({==},Arity.shape_valid(Builtin.Disjoint{n}))),
        Graph.valid_identity(Arity.vertices(Builtin.Disjoint{n}),Arity.edges(Builtin.Disjoint{n}),Arity.shape(Builtin.Disjoint{n})),
        Graph.valid_identity(Arity.vertices(Builtin.Disjoint{n}),Arity.edges(Builtin.Disjoint{n}),Arity.shape(Builtin.Disjoint{n})),
        Graph.identity_left(Arity.vertices(Builtin.Disjoint{n}),Arity.edges(Builtin.Disjoint{n}),Arity.vertices(Builtin.Disjoint{n}),Arity.edges(Builtin.Disjoint{n}),Graph.identity(Arity.vertices(Builtin.Disjoint{n}),Arity.edges(Builtin.Disjoint{n}))),
        Graph.identity_left(Arity.vertices(Builtin.Disjoint{n}),Arity.edges(Builtin.Disjoint{n}),Arity.vertices(Builtin.Disjoint{n}),Arity.edges(Builtin.Disjoint{n}),Graph.identity(Arity.vertices(Builtin.Disjoint{n}),Arity.edges(Builtin.Disjoint{n})))}
    case Builtin.SetValued{}:
      Vocabulary.At{(Arity.shape(Builtin.SetValued{}),({==},Arity.shape_valid(Builtin.SetValued{}))),
        Graph.valid_identity(Arity.vertices(Builtin.SetValued{}),Arity.edges(Builtin.SetValued{}),Arity.shape(Builtin.SetValued{})),
        Graph.valid_identity(Arity.vertices(Builtin.SetValued{}),Arity.edges(Builtin.SetValued{}),Arity.shape(Builtin.SetValued{})),
        Graph.identity_left(Arity.vertices(Builtin.SetValued{}),Arity.edges(Builtin.SetValued{}),Arity.vertices(Builtin.SetValued{}),Arity.edges(Builtin.SetValued{}),Graph.identity(Arity.vertices(Builtin.SetValued{}),Arity.edges(Builtin.SetValued{}))),
        Graph.identity_left(Arity.vertices(Builtin.SetValued{}),Arity.edges(Builtin.SetValued{}),Arity.vertices(Builtin.SetValued{}),Arity.edges(Builtin.SetValued{}),Graph.identity(Arity.vertices(Builtin.SetValued{}),Arity.edges(Builtin.SetValued{})))}
    case Builtin.Total{}:
      Vocabulary.At{(Arity.shape(Builtin.Total{}),({==},Arity.shape_valid(Builtin.Total{}))),
        Graph.valid_identity(Arity.vertices(Builtin.Total{}),Arity.edges(Builtin.Total{}),Arity.shape(Builtin.Total{})),
        Graph.valid_identity(Arity.vertices(Builtin.Total{}),Arity.edges(Builtin.Total{}),Arity.shape(Builtin.Total{})),
        Graph.identity_left(Arity.vertices(Builtin.Total{}),Arity.edges(Builtin.Total{}),Arity.vertices(Builtin.Total{}),Arity.edges(Builtin.Total{}),Graph.identity(Arity.vertices(Builtin.Total{}),Arity.edges(Builtin.Total{}))),
        Graph.identity_left(Arity.vertices(Builtin.Total{}),Arity.edges(Builtin.Total{}),Arity.vertices(Builtin.Total{}),Arity.edges(Builtin.Total{}),Graph.identity(Arity.vertices(Builtin.Total{}),Arity.edges(Builtin.Total{})))}
    case Builtin.SingleValued{}:
      Vocabulary.At{(Arity.shape(Builtin.SingleValued{}),({==},Arity.shape_valid(Builtin.SingleValued{}))),
        Graph.valid_identity(Arity.vertices(Builtin.SingleValued{}),Arity.edges(Builtin.SingleValued{}),Arity.shape(Builtin.SingleValued{})),
        Graph.valid_identity(Arity.vertices(Builtin.SingleValued{}),Arity.edges(Builtin.SingleValued{}),Arity.shape(Builtin.SingleValued{})),
        Graph.identity_left(Arity.vertices(Builtin.SingleValued{}),Arity.edges(Builtin.SingleValued{}),Arity.vertices(Builtin.SingleValued{}),Arity.edges(Builtin.SingleValued{}),Graph.identity(Arity.vertices(Builtin.SingleValued{}),Arity.edges(Builtin.SingleValued{}))),
        Graph.identity_left(Arity.vertices(Builtin.SingleValued{}),Arity.edges(Builtin.SingleValued{}),Arity.vertices(Builtin.SingleValued{}),Arity.edges(Builtin.SingleValued{}),Graph.identity(Arity.vertices(Builtin.SingleValued{}),Arity.edges(Builtin.SingleValued{})))}
    case Builtin.Inclusion{}:
      Vocabulary.At{(Arity.shape(Builtin.Inclusion{}),({==},Arity.shape_valid(Builtin.Inclusion{}))),
        Graph.valid_identity(Arity.vertices(Builtin.Inclusion{}),Arity.edges(Builtin.Inclusion{}),Arity.shape(Builtin.Inclusion{})),
        Graph.valid_identity(Arity.vertices(Builtin.Inclusion{}),Arity.edges(Builtin.Inclusion{}),Arity.shape(Builtin.Inclusion{})),
        Graph.identity_left(Arity.vertices(Builtin.Inclusion{}),Arity.edges(Builtin.Inclusion{}),Arity.vertices(Builtin.Inclusion{}),Arity.edges(Builtin.Inclusion{}),Graph.identity(Arity.vertices(Builtin.Inclusion{}),Arity.edges(Builtin.Inclusion{}))),
        Graph.identity_left(Arity.vertices(Builtin.Inclusion{}),Arity.edges(Builtin.Inclusion{}),Arity.vertices(Builtin.Inclusion{}),Arity.edges(Builtin.Inclusion{}),Graph.identity(Arity.vertices(Builtin.Inclusion{}),Arity.edges(Builtin.Inclusion{})))}
    case Builtin.TargetMultiplicity{r}:
      Vocabulary.At{(Arity.shape(Builtin.TargetMultiplicity{r}),({==},Arity.shape_valid(Builtin.TargetMultiplicity{r}))),
        Graph.valid_identity(Arity.vertices(Builtin.TargetMultiplicity{r}),Arity.edges(Builtin.TargetMultiplicity{r}),Arity.shape(Builtin.TargetMultiplicity{r})),
        Graph.valid_identity(Arity.vertices(Builtin.TargetMultiplicity{r}),Arity.edges(Builtin.TargetMultiplicity{r}),Arity.shape(Builtin.TargetMultiplicity{r})),
        Graph.identity_left(Arity.vertices(Builtin.TargetMultiplicity{r}),Arity.edges(Builtin.TargetMultiplicity{r}),Arity.vertices(Builtin.TargetMultiplicity{r}),Arity.edges(Builtin.TargetMultiplicity{r}),Graph.identity(Arity.vertices(Builtin.TargetMultiplicity{r}),Arity.edges(Builtin.TargetMultiplicity{r}))),
        Graph.identity_left(Arity.vertices(Builtin.TargetMultiplicity{r}),Arity.edges(Builtin.TargetMultiplicity{r}),Arity.vertices(Builtin.TargetMultiplicity{r}),Arity.edges(Builtin.TargetMultiplicity{r}),Graph.identity(Arity.vertices(Builtin.TargetMultiplicity{r}),Arity.edges(Builtin.TargetMultiplicity{r})))}
    case Builtin.SourceMultiplicity{r}:
      Vocabulary.At{(Arity.shape(Builtin.SourceMultiplicity{r}),({==},Arity.shape_valid(Builtin.SourceMultiplicity{r}))),
        Graph.valid_identity(Arity.vertices(Builtin.SourceMultiplicity{r}),Arity.edges(Builtin.SourceMultiplicity{r}),Arity.shape(Builtin.SourceMultiplicity{r})),
        Graph.valid_identity(Arity.vertices(Builtin.SourceMultiplicity{r}),Arity.edges(Builtin.SourceMultiplicity{r}),Arity.shape(Builtin.SourceMultiplicity{r})),
        Graph.identity_left(Arity.vertices(Builtin.SourceMultiplicity{r}),Arity.edges(Builtin.SourceMultiplicity{r}),Arity.vertices(Builtin.SourceMultiplicity{r}),Arity.edges(Builtin.SourceMultiplicity{r}),Graph.identity(Arity.vertices(Builtin.SourceMultiplicity{r}),Arity.edges(Builtin.SourceMultiplicity{r}))),
        Graph.identity_left(Arity.vertices(Builtin.SourceMultiplicity{r}),Arity.edges(Builtin.SourceMultiplicity{r}),Arity.vertices(Builtin.SourceMultiplicity{r}),Arity.edges(Builtin.SourceMultiplicity{r}),Graph.identity(Arity.vertices(Builtin.SourceMultiplicity{r}),Arity.edges(Builtin.SourceMultiplicity{r})))}

# [proof->req~formalcd-signature-extension~1]
def vocabulary() -> Vocabulary.Valid<Extension.Symbols(Unit),Extension.vertices(Unit,extra_vertices),Extension.edges(Unit,extra_edges),shape,Extension.include(Unit),code()>:
  Vocabulary.Valid{p => (Inl{p},{==}),Coherence.left_reflect(Builtin.Symbol,Unit),at}

def included() -> Embed.Embedded<Extension.Symbols(Unit),Extension.vertices(Unit,extra_vertices),Extension.edges(Unit,extra_edges),shape,Extension.include(Unit),Arity.Opposite,Bool,Arity.opposite(),code(),Builtin.Inverse{},Graph.identity(Arity.Opposite,Bool)>:
  Embed.formula(Extension.Symbols(Unit),Extension.vertices(Unit,extra_vertices),Extension.edges(Unit,extra_edges),shape,Extension.include(Unit),Arity.Opposite,Bool,
    Arity.opposite(),code(),Builtin.Inverse{},Graph.identity(Arity.Opposite,Bool),p => (Inl{p},{==}),at(Builtin.Inverse{}),Graph.valid_identity(Arity.Opposite,Bool,Arity.opposite()))

def projection_vertex(+x: Arity.Opposite) -> Arity.Opposite:
  Fn.observe(Arity.Opposite,Arity.Opposite,Graph.vertex_code(Arity.Opposite,Bool,Arity.Opposite,Bool,
    Embed.binding(Extension.Symbols(Unit),Extension.vertices(Unit,extra_vertices),Extension.edges(Unit,extra_edges),Extension.include(Unit),Arity.Opposite,Bool,code(),Builtin.Inverse{},Graph.identity(Arity.Opposite,Bool))),x,
    y => (perm_vertex(Candidate.relabel(),y),{==}))

def projection_edge(+x: Bool) -> Bool:
  Fn.observe(Bool,Bool,Graph.edge_code(Arity.Opposite,Bool,Arity.Opposite,Bool,
    Embed.binding(Extension.Symbols(Unit),Extension.vertices(Unit,extra_vertices),Extension.edges(Unit,extra_edges),Extension.include(Unit),Arity.Opposite,Bool,code(),Builtin.Inverse{},Graph.identity(Arity.Opposite,Bool))),x,
    y => (perm_edge(Candidate.relabel(),y),{==}))

def vertex_number(x: Arity.Opposite) -> Nat:
  match x:
    case Arity.Left{}: 0n
    case Arity.Right{}: 1n

def bool_number(x: Bool) -> Nat:
  match x:
    case False{}: 0n
    case True{}: 1n

def read_live(+b: Graph.Code<Arity.Opposite,Bool,Arity.Opposite,Bool>,
              live: Graph.Realizes(Arity.Opposite,Bool,Arity.Opposite,Bool,b)) -> Nat:
  match b:
    case Graph.Code{v,e}:
      match live:
        case (vertices,edges):
          vertex_number(Fn.observe(Arity.Opposite,Arity.Opposite,v,Arity.Left{},vertices))

def read_builtin(+p: Builtin.Symbol, +b: Graph.Code<Arity.vertices(p),Arity.edges(p),Arity.Opposite,Bool>,
                 valid: Graph.Valid(Arity.vertices(p),Arity.edges(p),Arity.Opposite,Bool,Arity.shape(p),Arity.opposite(),b)) -> Nat:
  match p:
    case Builtin.Inverse{}:
      read_live(b,Graph.realizes(Arity.Opposite,Bool,Arity.Opposite,Bool,Arity.opposite(),Arity.opposite(),b,valid))
    case Builtin.Commutation{}: 0n
    case Builtin.KeyFamily{n}: 0n
    case Builtin.Cover{n}: 0n
    case Builtin.Disjoint{n}: 0n
    case Builtin.SetValued{}: 0n
    case Builtin.Total{}: 0n
    case Builtin.SingleValued{}: 0n
    case Builtin.Inclusion{}: 0n
    case Builtin.TargetMultiplicity{r}: 0n
    case Builtin.SourceMultiplicity{r}: 0n

def read_symbol(+p: Extension.Symbols(Unit), +b: Graph.Code<vertices(p),edges(p),Arity.Opposite,Bool>,
                valid: Graph.Valid(vertices(p),edges(p),Arity.Opposite,Bool,shape(p),Arity.opposite(),b)) -> Nat:
  match p:
    case Inl{p}: read_builtin(p,b,valid)
    case Inr{p}: 0n

def read_formula(+f: Formula.Code<Extension.Symbols(Unit),Extension.vertices(Unit,extra_vertices),Extension.edges(Unit,extra_edges),Arity.Opposite,Bool>,
                 valid: Formula.Valid(Extension.Symbols(Unit),Extension.vertices(Unit,extra_vertices),Extension.edges(Unit,extra_edges),shape,Arity.Opposite,Bool,Arity.opposite(),f)) -> Nat:
  match f:
    case Formula.Formula{p,b}: read_symbol(p,b,valid)

def included_observation(value: Embed.Embedded<Extension.Symbols(Unit),Extension.vertices(Unit,extra_vertices),Extension.edges(Unit,extra_edges),shape,Extension.include(Unit),Arity.Opposite,Bool,Arity.opposite(),code(),Builtin.Inverse{},Graph.identity(Arity.Opposite,Bool)>) -> Nat:
  match value:
    case Embed.Embedded{f,valid,agrees}: read_formula(f,valid)

def unit_shape() -> Graph.Shape<Unit,Unit>:
  Graph.Shape{Fn.Code{x => Unit{}},Fn.Code{x => Unit{}}}

def repeated() -> Graph.Code<Arity.Fan<Index.At(2n)>,Index.At(2n),Unit,Unit>:
  Graph.Code{Fn.Code{x => Unit{}},Fn.Code{x => Unit{}}}

def repeated_valid() -> Graph.Valid(Arity.Fan<Index.At(2n)>,Index.At(2n),Unit,Unit,Arity.fan_in(2n),unit_shape(),repeated()):
  (v => (Unit{},{==}),e => (Unit{},({==},({==},{==}))))

# Repeated arguments remain two arity positions with one common edge image.
# [proof->req~formalcd-signature-extension~1]
def repeated_included() -> Embed.Embedded<Extension.Symbols(Unit),Extension.vertices(Unit,extra_vertices),Extension.edges(Unit,extra_edges),shape,Extension.include(Unit),Unit,Unit,unit_shape(),code(),Builtin.Cover{2n},repeated()>:
  Embed.formula(Extension.Symbols(Unit),Extension.vertices(Unit,extra_vertices),Extension.edges(Unit,extra_edges),shape,Extension.include(Unit),Unit,Unit,unit_shape(),code(),Builtin.Cover{2n},repeated(),
    p => (Inl{p},{==}),at(Builtin.Cover{2n}),repeated_valid())

def nat_shape() -> Graph.Shape<Nat,Unit>:
  Graph.Shape{Fn.Code{x => 0n},Fn.Code{x => 0n}}

def empty_edge(x: Index.At(0n)) -> Unit:
  Index.absurd(Unit,Index.empty(x))

def isolated(+value: Nat) -> Graph.Code<Arity.Fan<Index.At(0n)>,Index.At(0n),Nat,Unit>:
  Graph.Code{Fn.Code{x => value},Fn.Code{empty_edge}}

def isolated_valid(+value: Nat) -> Graph.Valid(Arity.Fan<Index.At(0n)>,Index.At(0n),Nat,Unit,Arity.fan_out(0n),nat_shape(),isolated(value)):
  (v => (value,{==}),e => Index.absurd(Graph.EdgeAt(Arity.Fan<Index.At(0n)>,Index.At(0n),Nat,Unit,
    Arity.fan_out(0n),nat_shape(),isolated(value),e),Index.empty(e)))

# [proof->req~formalcd-signature-extension~1]
def isolated_included(+value: Nat) -> Embed.Embedded<Extension.Symbols(Unit),Extension.vertices(Unit,extra_vertices),Extension.edges(Unit,extra_edges),shape,Extension.include(Unit),Nat,Unit,nat_shape(),code(),Builtin.KeyFamily{0n},isolated(value)>:
  Embed.formula(Extension.Symbols(Unit),Extension.vertices(Unit,extra_vertices),Extension.edges(Unit,extra_edges),shape,Extension.include(Unit),Nat,Unit,nat_shape(),code(),Builtin.KeyFamily{0n},isolated(value),
    p => (Inl{p},{==}),at(Builtin.KeyFamily{0n}),isolated_valid(value))

def isolated_observation(+value: Nat) -> Nat:
  Fn.observe(Arity.Fan<Index.At(0n)>,Nat,Graph.vertex_code(Arity.Fan<Index.At(0n)>,Index.At(0n),Nat,Unit,
    Embed.binding(Extension.Symbols(Unit),Extension.vertices(Unit,extra_vertices),Extension.edges(Unit,extra_edges),Extension.include(Unit),Nat,Unit,code(),Builtin.KeyFamily{0n},isolated(value))),Arity.Center{},
    v => (value,{==}))

def original_meaning(p: Builtin.Symbol, b: Graph.Code<Arity.vertices(p),Arity.edges(p),Arity.Opposite,Bool>) -> Type:
  match p:
    case Builtin.Inverse{}:
      match b:
        case Graph.Code{Fn.Code{v},e}: {v(Arity.Left{}) == Arity.Left{} : Arity.Opposite}
    case Builtin.Commutation{}: Unit
    case Builtin.KeyFamily{n}: Unit
    case Builtin.Cover{n}: Unit
    case Builtin.Disjoint{n}: Unit
    case Builtin.SetValued{}: Unit
    case Builtin.Total{}: Unit
    case Builtin.SingleValued{}: Unit
    case Builtin.Inclusion{}: Unit
    case Builtin.TargetMultiplicity{r}: Unit
    case Builtin.SourceMultiplicity{r}: Unit

def original_respects(+p: Builtin.Symbol, +b: Graph.Code<Arity.vertices(p),Arity.edges(p),Arity.Opposite,Bool>,
                      +c: Graph.Code<Arity.vertices(p),Arity.edges(p),Arity.Opposite,Bool>,
                      same: Graph.Same(Arity.vertices(p),Arity.edges(p),Arity.Opposite,Bool,b,c), proof: original_meaning(p,b)) -> original_meaning(p,c):
  match p:
    case Builtin.Inverse{}:
      match b c:
        case Graph.Code{Fn.Code{bv},be} Graph.Code{Fn.Code{cv},ce}:
          match same:
            case (vs,es):
              Equal.trans(Arity.Opposite,cv(Arity.Left{}),bv(Arity.Left{}),Arity.Left{},Equal.sym(Arity.Opposite,bv(Arity.Left{}),cv(Arity.Left{}),vs(Arity.Left{})),proof)
    case Builtin.Commutation{}: proof
    case Builtin.KeyFamily{n}: proof
    case Builtin.Cover{n}: proof
    case Builtin.Disjoint{n}: proof
    case Builtin.SetValued{}: proof
    case Builtin.Total{}: proof
    case Builtin.SingleValued{}: proof
    case Builtin.Inclusion{}: proof
    case Builtin.TargetMultiplicity{r}: proof
    case Builtin.SourceMultiplicity{r}: proof

def extra_meaning(p: Unit, b: Graph.Code<Unit,Empty,Arity.Opposite,Bool>) -> Type:
  match b:
    case Graph.Code{Fn.Code{v},e}: {v(Unit{}) == Arity.Right{} : Arity.Opposite}

def extra_respects(+p: Unit, +b: Graph.Code<Unit,Empty,Arity.Opposite,Bool>, +c: Graph.Code<Unit,Empty,Arity.Opposite,Bool>,
                   same: Graph.Same(Unit,Empty,Arity.Opposite,Bool,b,c), proof: extra_meaning(p,b)) -> extra_meaning(p,c):
  match b c:
    case Graph.Code{Fn.Code{bv},be} Graph.Code{Fn.Code{cv},ce}:
      match same:
        case (vs,es):
          Equal.trans(Arity.Opposite,cv(Unit{}),bv(Unit{}),Arity.Right{},Equal.sym(Arity.Opposite,bv(Unit{}),cv(Unit{}),vs(Unit{})),proof)

def combined_meaning(p: Extension.Symbols(Unit), b: Graph.Code<vertices(p),edges(p),Arity.Opposite,Bool>) -> Type:
  Extension.meaning(Unit,extra_vertices,extra_edges,Arity.Opposite,Bool,original_meaning,extra_meaning,p,b)

# [proof->req~formalcd-signature-extension~1]
def interpretation() -> Semantics.Interpretation<Extension.Symbols(Unit),Extension.vertices(Unit,extra_vertices),Extension.edges(Unit,extra_edges),Arity.Opposite,Bool>:
  Extension.interpretation(Unit,extra_vertices,extra_edges,Arity.Opposite,Bool,Arity.opposite(),Arity.opposite_valid(),
    original_meaning,extra_meaning,original_respects,extra_respects)

# [proof->req~formalcd-signature-extension~1]
def restricted_interpretation() -> Semantics.Interpretation<Builtin.Symbol,Arity.vertices,Arity.edges,Arity.Opposite,Bool>:
  Meaning.interpretation(Extension.Symbols(Unit),Extension.vertices(Unit,extra_vertices),Extension.edges(Unit,extra_edges),shape,Extension.include(Unit),Arity.Opposite,Bool,code(),vocabulary(),interpretation())

# A relabeled formula is evaluated after the actual arity projection.
# [proof->req~formalcd-signature-extension~1]
def satisfies_permuted() -> Meaning.Restricted<Extension.Symbols(Unit),Extension.vertices(Unit,extra_vertices),Extension.edges(Unit,extra_edges),Extension.include(Unit),Arity.Opposite,Bool,
    code(),combined_meaning,Builtin.Inverse{},Graph.compose(Arity.Opposite,Bool,Arity.Opposite,Bool,Arity.Opposite,Bool,perm_map(Candidate.relabel()),Graph.identity(Arity.Opposite,Bool))>:
  Meaning.satisfies_forward(Extension.Symbols(Unit),Extension.vertices(Unit,extra_vertices),Extension.edges(Unit,extra_edges),Extension.include(Unit),Arity.Opposite,Bool,Arity.Opposite,Bool,
    code(),combined_meaning,Builtin.Inverse{},perm_map(Candidate.relabel()),Graph.identity(Arity.Opposite,Bool),perm_vertex_inverse(Candidate.relabel(),Arity.Left{}))

# [proof->req~formalcd-signature-extension~1]
def recovered() -> original_meaning(Builtin.Inverse{},Graph.identity(Arity.Opposite,Bool)):
  Extension.recover_forward(Unit,extra_vertices,extra_edges,Arity.Opposite,Bool,original_meaning,extra_meaning,original_respects,
    Builtin.Inverse{},Graph.identity(Arity.Opposite,Bool),
    Extension.recover_backward(Unit,extra_vertices,extra_edges,Arity.Opposite,Bool,original_meaning,extra_meaning,original_respects,
      Builtin.Inverse{},Graph.identity(Arity.Opposite,Bool),{==}))

def no_extra_edge(e: Empty) -> Bool:
  match e:

def extra_binding() -> Graph.Code<Unit,Empty,Arity.Opposite,Bool>:
  Graph.Code{Fn.Code{x => Arity.Right{}},Fn.Code{no_extra_edge}}

# [proof->req~formalcd-signature-extension~1]
def extra_satisfied() -> combined_meaning(Inr{Unit{}},extra_binding()):
  {==}

# [proof->req~formalcd-signature-extension~1]
def actual_injectivity(+a: Nat, +b: Nat,
    first: Embed.Embedded<Extension.Symbols(Unit),Extension.vertices(Unit,extra_vertices),Extension.edges(Unit,extra_edges),shape,Extension.include(Unit),Nat,Unit,nat_shape(),code(),Builtin.KeyFamily{0n},isolated(a)>,
    second: Embed.Embedded<Extension.Symbols(Unit),Extension.vertices(Unit,extra_vertices),Extension.edges(Unit,extra_edges),shape,Extension.include(Unit),Nat,Unit,nat_shape(),code(),Builtin.KeyFamily{0n},isolated(b)>,
    same: FormulaEquality.SameResults(Extension.Symbols(Unit),Extension.vertices(Unit,extra_vertices),Extension.edges(Unit,extra_edges),shape,Extension.include(Unit),Nat,Unit,nat_shape(),code(),Builtin.KeyFamily{0n},Builtin.KeyFamily{0n},isolated(a),isolated(b),first,second)) ->
    Formula.Same(Builtin.Symbol,Arity.vertices,Arity.edges,Nat,Unit,
      Formula.Formula{Builtin.KeyFamily{0n},isolated(a)},Formula.Formula{Builtin.KeyFamily{0n},isolated(b)}):
  FormulaEquality.embedded_injective(Extension.Symbols(Unit),Extension.vertices(Unit,extra_vertices),Extension.edges(Unit,extra_edges),shape,Extension.include(Unit),Nat,Unit,nat_shape(),code(),Builtin.KeyFamily{0n},Builtin.KeyFamily{0n},isolated(a),isolated(b),
    Coherence.left_reflect(Builtin.Symbol,Unit),at(Builtin.KeyFamily{0n}),first,second,same)

def unit_number(x: Unit) -> Nat:
  0n

def repeated_observation() -> Nat:
  unit_number(Fn.observe(Index.At(2n),Unit,Graph.edge_code(Arity.Fan<Index.At(2n)>,Index.At(2n),Unit,Unit,
    Embed.binding(Extension.Symbols(Unit),Extension.vertices(Unit,extra_vertices),Extension.edges(Unit,extra_edges),Extension.include(Unit),Unit,Unit,code(),Builtin.Cover{2n},repeated())),Index.next(1n,Index.zero(0n)),
    e => (Unit{},{==})))

def extra_observation() -> Nat:
  vertex_number(Fn.observe(Unit,Arity.Opposite,Graph.vertex_code(Unit,Empty,Arity.Opposite,Bool,extra_binding()),Unit{},v => (Arity.Right{},{==})))

def main() -> List<&2,Nat>:
  [included_observation(included()),bool_number(projection_edge(False{})),repeated_observation(),isolated_observation(7n),extra_observation()]
