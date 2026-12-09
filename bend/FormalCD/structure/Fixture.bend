import Base
import ./Name.bend as Name
import ./Metadata.bend as Metadata
import ./Arrow.bend as Arrow
import ./Raw.bend as Raw
import ../vocabulary/Builtins.bend as Builtins
import ../../DPGraph/signature/Vocabulary.bend as Symbol
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/restriction/Model.bend as Model

# [impl->req~formalcd-examples~1]
type Edge is Data:
  FirstInclusion{}
  SecondInclusion{}
  OrdinaryArrow{}
  BagArrow{}
  AuthoredBag{}

def source(edge: Edge) -> Nat:
  match edge:
    case FirstInclusion{}: 1n
    case SecondInclusion{}: 2n
    case OrdinaryArrow{}: 3n
    case BagArrow{}: 3n
    case AuthoredBag{}: 3n

def target(edge: Edge) -> Nat:
  match edge:
    case FirstInclusion{}: 3n
    case SecondInclusion{}: 3n
    case OrdinaryArrow{}: 0n
    case BagArrow{}: 0n
    case AuthoredBag{}: 0n

def shape() -> Graph.Shape<Nat,Edge>:
  Graph.Shape{Fn.Code{source},Fn.Code{target}}

def live() -> Graph.ShapeValid(Nat,Edge,shape()):
  (e => (source(e),{==}),e => (target(e),{==}))

def unit_name() -> Name.Name:
  Name.Name{"Unit",{==}}

def node_name() -> Name.Name:
  Name.Name{"Node",{==}}

def registry() -> Metadata.Registry<Unit>:
  Metadata.Registry{Fn.Code{i => unit_name()},Fn.Code{i => Metadata.Singleton{}}}

def class_name(n: Nat) -> Name.Name:
  match n:
    case 0n: unit_name()
    case 1n+p: node_name()

def predefined(n: Nat) -> Metadata.Annotation<Unit>:
  match n:
    case 0n: Metadata.Predefined{Unit{}}
    case 1n+p: Metadata.NoPredefined{}

def map_name(e: Edge) -> Name.Name:
  match e:
    case FirstInclusion{}: Name.inclusion()
    case SecondInclusion{}: Name.inclusion()
    case OrdinaryArrow{}: Name.Name{"values",{==}}
    case BagArrow{}: Name.Name{"bag",{==}}
    case AuthoredBag{}: Name.Name{"bag",{==}}

def mode(e: Edge) -> Metadata.Mode:
  match e:
    case FirstInclusion{}: Metadata.Inclusion{}
    case SecondInclusion{}: Metadata.Inclusion{}
    case OrdinaryArrow{}: Metadata.Ordinary{}
    case BagArrow{}: Metadata.Bag{}
    case AuthoredBag{}: Metadata.Bag{}

def metadata() -> Metadata.Code<Nat,Edge,Unit>:
  Metadata.Code{Fn.Code{class_name},Fn.Code{map_name},Fn.Code{predefined},Fn.Code{mode}}

def has_predefined(-Id: Data, a: Metadata.Annotation<Id>) -> Bool:
  match a:
    case Metadata.NoPredefined{}: False{}
    case Metadata.Predefined{i}: True{}

def no_some(-Id: Data, +i: Id, h: {Metadata.NoPredefined{} == Metadata.Predefined{i} : Metadata.Annotation<Id>}) -> Empty:
  Logic.false_true(Equal.cong(Metadata.Annotation<Id>,Bool,has_predefined(Id),Metadata.NoPredefined{},Metadata.Predefined{i},h))

def some_no(-Id: Data, +i: Id, h: {Metadata.Predefined{i} == Metadata.NoPredefined{} : Metadata.Annotation<Id>}) -> Empty:
  no_some(Id,i,Equal.sym(Metadata.Annotation<Id>,Metadata.Predefined{i},Metadata.NoPredefined{},h))

def is_inclusion(mode: Metadata.Mode) -> Bool:
  match mode:
    case Metadata.Ordinary{}: False{}
    case Metadata.Bag{}: False{}
    case Metadata.Inclusion{}: True{}

def is_ordinary(mode: Metadata.Mode) -> Bool:
  match mode:
    case Metadata.Ordinary{}: True{}
    case Metadata.Bag{}: False{}
    case Metadata.Inclusion{}: False{}

def not_inclusion(+m: Metadata.Mode, hm: {is_inclusion(m) == False{} : Bool}, h: {m == Metadata.Inclusion{} : Metadata.Mode}) -> Empty:
  Logic.false_true(Equal.trans(Bool,False{},is_inclusion(m),True{},Equal.sym(Bool,is_inclusion(m),False{},hm),Equal.cong(Metadata.Mode,Bool,is_inclusion,m,Metadata.Inclusion{},h)))

def canonical(+n: Nat, +i: Unit, h: {predefined(n) == Metadata.Predefined{i} : Metadata.Annotation<Unit>}) -> Name.Same(class_name(n),unit_name()):
  match n:
    case 0n: {==}
    case 1n+p:
      Logic.absurd(Name.Same(node_name(),unit_name()),no_some(Unit,i,h))

def unreserved(+n: Nat, h: {predefined(n) == Metadata.NoPredefined{} : Metadata.Annotation<Unit>}, +i: Unit,
               eq: Name.Same(unit_name(),class_name(n))) -> Empty:
  match n:
    case 0n:
      some_no(Unit,Unit{},h)
    case 1n+p:
      Logic.false_true(Equal.sym(Bool,True{},False{},Equal.cong(String,Bool,String.eq("Unit"),"Unit","Node",eq)))

def unique(+v: Nat, +w: Nat, +i: Unit,
           hv: {predefined(v) == Metadata.Predefined{i} : Metadata.Annotation<Unit>},
           hw: {predefined(w) == Metadata.Predefined{i} : Metadata.Annotation<Unit>}) -> {v == w : Nat}:
  match v:
    case 0n:
      match w:
        case 0n: {==}
        case 1n+p:
          Logic.absurd({0n == 1n+p : Nat},no_some(Unit,i,hw))
    case 1n+p:
      Logic.absurd({1n+p == w : Nat},no_some(Unit,i,hv))

def inclusion_name(+e: Edge, h: {mode(e) == Metadata.Inclusion{} : Metadata.Mode}) -> Name.Same(map_name(e),Name.inclusion()):
  match e:
    case FirstInclusion{}: {==}
    case SecondInclusion{}: {==}
    case OrdinaryArrow{}:
      Logic.absurd(Name.Same(map_name(OrdinaryArrow{}),Name.inclusion()),not_inclusion(Metadata.Ordinary{},{==},h))
    case BagArrow{}:
      Logic.absurd(Name.Same(map_name(BagArrow{}),Name.inclusion()),not_inclusion(Metadata.Bag{},{==},h))
    case AuthoredBag{}:
      Logic.absurd(Name.Same(map_name(AuthoredBag{}),Name.inclusion()),not_inclusion(Metadata.Bag{},{==},h))

# [proof->req~formalcd-naming~1]
def naming() -> Metadata.Naming<Nat,Edge,Unit,registry(),metadata()>:
  Metadata.Naming{canonical,unreserved,unique,inclusion_name}

type Choice<-P: Type, -Q: Type> is Type:
  First{proof: P}
  Second{proof: Q}

def Same(-e: Edge, b: Graph.Code<Arity.Unary,Unit,Nat,Edge>) -> Type:
  Graph.Same(Arity.Unary,Unit,Nat,Edge,Arrow.binding(Nat,Edge,shape(),e),b)

# One effective declaration set contains both required and authored formulas.
def declarations(p: Symbol.Symbol, b: Graph.Code<Arity.vertices(p),Arity.edges(p),Nat,Edge>) -> Type:
  match p:
    case Symbol.Inclusion{}: Choice<Same(FirstInclusion{},b),Same(SecondInclusion{},b)>
    case Symbol.SetValued{}: Choice<Same(OrdinaryArrow{},b),Same(AuthoredBag{},b)>
    case Symbol.Total{}: Same(OrdinaryArrow{},b)
    case Symbol.Inverse{}: Empty
    case Symbol.Commutation{}: Empty
    case Symbol.KeyFamily{n}: Empty
    case Symbol.Cover{n}: Empty
    case Symbol.Disjoint{n}: Empty
    case Symbol.SingleValued{}: Empty
    case Symbol.TargetMultiplicity{r}: Empty
    case Symbol.SourceMultiplicity{r}: Empty

def extend_choice(-e: Edge, -f: Edge, +b: Graph.Code<Arity.Unary,Unit,Nat,Edge>, +c: Graph.Code<Arity.Unary,Unit,Nat,Edge>,
                  same: Graph.Same(Arity.Unary,Unit,Nat,Edge,b,c), member: Choice<Same(e,b),Same(f,b)>) -> Choice<Same(e,c),Same(f,c)>:
  match member:
    case First{h}: First{Graph.trans(Arity.Unary,Unit,Nat,Edge,Arrow.binding(Nat,Edge,shape(),e),b,c,h,same)}
    case Second{h}: Second{Graph.trans(Arity.Unary,Unit,Nat,Edge,Arrow.binding(Nat,Edge,shape(),f),b,c,h,same)}

def respects(+p: Symbol.Symbol, +b: Graph.Code<Arity.vertices(p),Arity.edges(p),Nat,Edge>, +c: Graph.Code<Arity.vertices(p),Arity.edges(p),Nat,Edge>,
             same: Graph.Same(Arity.vertices(p),Arity.edges(p),Nat,Edge,b,c), member: declarations(p,b)) -> declarations(p,c):
  match p:
    case Symbol.Inclusion{}: extend_choice(FirstInclusion{},SecondInclusion{},b,c,same,member)
    case Symbol.SetValued{}: extend_choice(OrdinaryArrow{},AuthoredBag{},b,c,same,member)
    case Symbol.Total{}: Graph.trans(Arity.Unary,Unit,Nat,Edge,Arrow.binding(Nat,Edge,shape(),OrdinaryArrow{}),b,c,member,same)
    case Symbol.Inverse{}: member
    case Symbol.Commutation{}: member
    case Symbol.KeyFamily{n}: member
    case Symbol.Cover{n}: member
    case Symbol.Disjoint{n}: member
    case Symbol.SingleValued{}: member
    case Symbol.TargetMultiplicity{r}: member
    case Symbol.SourceMultiplicity{r}: member

def object() -> Diagram.Object<Symbol.Symbol,Arity.vertices,Arity.edges,Nat,Edge>:
  Diagram.Object{shape(),live(),declarations,respects}

def raw() -> Raw.Raw<Symbol.Symbol,Arity.vertices,Arity.edges,Nat,Edge,Unit>:
  Raw.Raw{object(),metadata()}

def not_ordinary(+m: Metadata.Mode, hm: {is_ordinary(m) == False{} : Bool}, h: {m == Metadata.Ordinary{} : Metadata.Mode}) -> Empty:
  Logic.false_true(Equal.trans(Bool,False{},is_ordinary(m),True{},Equal.sym(Bool,is_ordinary(m),False{},hm),Equal.cong(Metadata.Mode,Bool,is_ordinary,m,Metadata.Ordinary{},h)))

def inclusion_member(+e: Edge, h: {mode(e) == Metadata.Inclusion{} : Metadata.Mode}) ->
    declarations(Symbol.Inclusion{},Arrow.inclusion(Symbol.Symbol,Arity.vertices,Arity.edges,Builtins.include,Nat,Edge,Builtins.code(),shape(),e)):
  match e:
    case FirstInclusion{}: First{Graph.refl(Arity.Unary,Unit,Nat,Edge,Arrow.binding(Nat,Edge,shape(),FirstInclusion{}))}
    case SecondInclusion{}: Second{Graph.refl(Arity.Unary,Unit,Nat,Edge,Arrow.binding(Nat,Edge,shape(),SecondInclusion{}))}
    case OrdinaryArrow{}: Logic.absurd(declarations(Symbol.Inclusion{},Arrow.binding(Nat,Edge,shape(),OrdinaryArrow{})),not_inclusion(Metadata.Ordinary{},{==},h))
    case BagArrow{}: Logic.absurd(declarations(Symbol.Inclusion{},Arrow.binding(Nat,Edge,shape(),BagArrow{})),not_inclusion(Metadata.Bag{},{==},h))
    case AuthoredBag{}: Logic.absurd(declarations(Symbol.Inclusion{},Arrow.binding(Nat,Edge,shape(),AuthoredBag{})),not_inclusion(Metadata.Bag{},{==},h))

def ordinary_member(+e: Edge, h: {mode(e) == Metadata.Ordinary{} : Metadata.Mode}) ->
    declarations(Symbol.SetValued{},Arrow.set_valued(Symbol.Symbol,Arity.vertices,Arity.edges,Builtins.include,Nat,Edge,Builtins.code(),shape(),e)):
  match e:
    case FirstInclusion{}: Logic.absurd(declarations(Symbol.SetValued{},Arrow.binding(Nat,Edge,shape(),FirstInclusion{})),not_ordinary(Metadata.Inclusion{},{==},h))
    case SecondInclusion{}: Logic.absurd(declarations(Symbol.SetValued{},Arrow.binding(Nat,Edge,shape(),SecondInclusion{})),not_ordinary(Metadata.Inclusion{},{==},h))
    case OrdinaryArrow{}: First{Graph.refl(Arity.Unary,Unit,Nat,Edge,Arrow.binding(Nat,Edge,shape(),OrdinaryArrow{}))}
    case BagArrow{}: Logic.absurd(declarations(Symbol.SetValued{},Arrow.binding(Nat,Edge,shape(),BagArrow{})),not_ordinary(Metadata.Bag{},{==},h))
    case AuthoredBag{}: Logic.absurd(declarations(Symbol.SetValued{},Arrow.binding(Nat,Edge,shape(),AuthoredBag{})),not_ordinary(Metadata.Bag{},{==},h))

# [proof->req~formalcd-declarations~1]
def defaults() -> Raw.Defaults<Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Nat,Edge,Unit,Builtins.code(),shape(),declarations,metadata()>:
  Raw.Defaults{
    e => h => (Arrow.inclusion_valid(Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Nat,Edge,Builtins.code(),shape(),e,Builtins.at(Symbol.Inclusion{}),live()),inclusion_member(e,h)),
    e => h => (Arrow.set_valued_valid(Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Nat,Edge,Builtins.code(),shape(),e,Builtins.at(Symbol.SetValued{}),live()),ordinary_member(e,h))}

# [proof->req~formalcd-structure~1]
def well_formed() -> Raw.WellFormed(Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Nat,Edge,Unit,registry(),Builtins.code(),raw()):
  (naming(),defaults())

def diagram() -> Raw.CD<Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Nat,Edge,Unit,registry(),Builtins.code()>:
  Raw.CD{raw(),well_formed()}

def is_bag_arrow(e: Edge) -> Bool:
  match e:
    case FirstInclusion{}: False{}
    case SecondInclusion{}: False{}
    case OrdinaryArrow{}: False{}
    case BagArrow{}: True{}
    case AuthoredBag{}: False{}

def bag_reject(-e: Edge, not_bag: {is_bag_arrow(e) == False{} : Bool}, same: Same(e,Arrow.binding(Nat,Edge,shape(),BagArrow{}))) -> Empty:
  match same:
    case (vertices,edges):
      Logic.false_true(Equal.trans(Bool,False{},is_bag_arrow(e),True{},Equal.sym(Bool,is_bag_arrow(e),False{},not_bag),Equal.cong(Edge,Bool,is_bag_arrow,e,BagArrow{},edges(Unit{}))))

# [proof->req~formalcd-declarations~1]
def bag_no_default(member: declarations(Symbol.SetValued{},Arrow.binding(Nat,Edge,shape(),BagArrow{}))) -> Empty:
  match member:
    case First{same}: bag_reject(OrdinaryArrow{},{==},same)
    case Second{same}: bag_reject(AuthoredBag{},{==},same)

# [proof->req~formalcd-declarations~1]
def authored_bag() -> Diagram.Declared(Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Nat,Edge,shape(),declarations,
                                       Symbol.SetValued{},Arrow.binding(Nat,Edge,shape(),AuthoredBag{})):
  (Arrow.valid(Nat,Edge,shape(),AuthoredBag{},live()),Second{Graph.refl(Arity.Unary,Unit,Nat,Edge,Arrow.binding(Nat,Edge,shape(),AuthoredBag{}))})

# [proof->req~formalcd-declarations~1]
def authored_total() -> Diagram.Declared(Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Nat,Edge,shape(),declarations,
                                         Symbol.Total{},Arrow.binding(Nat,Edge,shape(),OrdinaryArrow{})):
  (Arrow.valid(Nat,Edge,shape(),OrdinaryArrow{},live()),Graph.refl(Arity.Unary,Unit,Nat,Edge,Arrow.binding(Nat,Edge,shape(),OrdinaryArrow{})))

# Ordinary and authored-bag arrows have equal endpoints but different identities.
# This production candidate produces an actual supported set-valued binding.
def candidate_edge(e: Edge) -> Edge:
  e

def candidate(+e: Edge) -> Graph.Code<Arity.Unary,Unit,Nat,Edge>:
  Arrow.set_valued(Symbol.Symbol,Arity.vertices,Arity.edges,Builtins.include,Nat,Edge,Builtins.code(),shape(),candidate_edge(e))

def candidate_valid(+e: Edge) -> Graph.Valid(Arity.Unary,Unit,Nat,Edge,Arity.unary(),shape(),candidate(e)):
  Arrow.set_valued_valid(Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Nat,Edge,Builtins.code(),shape(),candidate_edge(e),Builtins.at(Symbol.SetValued{}),live())

# This fixed helper does not mention the mutable implementation.
def original_binding(+e: Edge) -> Graph.Same(Arity.Unary,Unit,Nat,Edge,
    Arrow.set_valued(Symbol.Symbol,Arity.vertices,Arity.edges,Builtins.include,Nat,Edge,Builtins.code(),shape(),e),Arrow.binding(Nat,Edge,shape(),e)):
  Graph.refl(Arity.Unary,Unit,Nat,Edge,Arrow.binding(Nat,Edge,shape(),e))

# Naming-invalid raw metadata remains constructible and inspectable.
def wrong_predefined_metadata() -> Metadata.Code<Nat,Edge,Unit>:
  Metadata.Code{Fn.Code{x => node_name()},Fn.Code{map_name},Fn.Code{predefined},Fn.Code{mode}}

def reserved_user_metadata() -> Metadata.Code<Nat,Edge,Unit>:
  Metadata.Code{Fn.Code{class_name},Fn.Code{map_name},Fn.Code{x => Metadata.NoPredefined{}},Fn.Code{mode}}

def duplicate_metadata() -> Metadata.Code<Nat,Edge,Unit>:
  Metadata.Code{Fn.Code{x => unit_name()},Fn.Code{map_name},Fn.Code{x => Metadata.Predefined{Unit{}}},Fn.Code{mode}}

def wrong_inclusion_metadata() -> Metadata.Code<Nat,Edge,Unit>:
  Metadata.Code{Fn.Code{class_name},Fn.Code{x => node_name()},Fn.Code{predefined},Fn.Code{mode}}

def raw_with(metadata: Metadata.Code<Nat,Edge,Unit>) -> Raw.Raw<Symbol.Symbol,Arity.vertices,Arity.edges,Nat,Edge,Unit>:
  Raw.Raw{object(),metadata}

# [proof->req~formalcd-naming~1]
def wrong_predefined_rejected(h: Metadata.Naming<Nat,Edge,Unit,registry(),wrong_predefined_metadata()>) -> Empty:
  match h:
    case Metadata.Naming{canonical,user,unique,inclusion}:
      unreserved(1n,{==},Unit{},Name.sym(node_name(),unit_name(),canonical(0n,Unit{},{==})))

# [proof->req~formalcd-naming~1]
def reserved_user_rejected(h: Metadata.Naming<Nat,Edge,Unit,registry(),reserved_user_metadata()>) -> Empty:
  match h:
    case Metadata.Naming{canonical,user,unique,inclusion}:
      user(0n,{==},Unit{},{==})

def zero(n: Nat) -> Bool:
  match n:
    case 0n: True{}
    case 1n+p: False{}

# [proof->req~formalcd-naming~1]
def duplicate_rejected(h: Metadata.Naming<Nat,Edge,Unit,registry(),duplicate_metadata()>) -> Empty:
  match h:
    case Metadata.Naming{canonical,user,unique,inclusion}:
      Logic.false_true(Equal.sym(Bool,True{},False{},Equal.cong(Nat,Bool,zero,0n,1n,unique(0n,1n,Unit{},{==},{==}))))

# [proof->req~formalcd-naming~1]
def wrong_inclusion_rejected(h: Metadata.Naming<Nat,Edge,Unit,registry(),wrong_inclusion_metadata()>) -> Empty:
  match h:
    case Metadata.Naming{canonical,user,unique,inclusion}:
      Logic.false_true(Equal.sym(Bool,True{},False{},Equal.cong(String,Bool,String.eq("Node"),"Node","isA",inclusion(FirstInclusion{},{==}))))

def empty_declarations(p: Symbol.Symbol, b: Graph.Code<Arity.vertices(p),Arity.edges(p),Nat,Edge>) -> Type:
  Empty

def empty_respects(+p: Symbol.Symbol, +b: Graph.Code<Arity.vertices(p),Arity.edges(p),Nat,Edge>, +c: Graph.Code<Arity.vertices(p),Arity.edges(p),Nat,Edge>,
                   same: Graph.Same(Arity.vertices(p),Arity.edges(p),Nat,Edge,b,c), member: Empty) -> Empty:
  member

def missing_raw() -> Raw.Raw<Symbol.Symbol,Arity.vertices,Arity.edges,Nat,Edge,Unit>:
  Raw.Raw{Diagram.Object{shape(),live(),empty_declarations,empty_respects},metadata()}

def empty_member(-p: Symbol.Symbol, -b: Graph.Code<Arity.vertices(p),Arity.edges(p),Nat,Edge>,
                 member: Diagram.Declared(Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Nat,Edge,shape(),empty_declarations,p,b)) -> Empty:
  match member:
    case (valid,proof): proof

# [proof->req~formalcd-declarations~1]
def missing_inclusion(h: Raw.WellFormed(Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Nat,Edge,Unit,registry(),Builtins.code(),missing_raw())) -> Empty:
  match h:
    case (names,Raw.Defaults{inclusion,ordinary}):
      empty_member(Symbol.Inclusion{},Arrow.inclusion(Symbol.Symbol,Arity.vertices,Arity.edges,Builtins.include,Nat,Edge,Builtins.code(),shape(),FirstInclusion{}),inclusion(FirstInclusion{},{==}))

# [proof->req~formalcd-declarations~1]
def missing_ordinary(h: Raw.WellFormed(Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Nat,Edge,Unit,registry(),Builtins.code(),missing_raw())) -> Empty:
  match h:
    case (names,Raw.Defaults{inclusion,ordinary}):
      empty_member(Symbol.SetValued{},Arrow.set_valued(Symbol.Symbol,Arity.vertices,Arity.edges,Builtins.include,Nat,Edge,Builtins.code(),shape(),OrdinaryArrow{}),ordinary(OrdinaryArrow{},{==}))

# This valid syntax has no model for an interpretation with empty meanings.
# An explicit interpretation/model assumption is therefore indispensable.
def no_meaning(-U: Data, -G: Data, p: Symbol.Symbol, b: Graph.Code<Arity.vertices(p),Arity.edges(p),U,G>) -> Type:
  Empty

def no_meaning_respects(-U: Data, -G: Data, +p: Symbol.Symbol, +b: Graph.Code<Arity.vertices(p),Arity.edges(p),U,G>, +c: Graph.Code<Arity.vertices(p),Arity.edges(p),U,G>,
                       same: Graph.Same(Arity.vertices(p),Arity.edges(p),U,G,b,c), proof: Empty) -> Empty:
  proof

# [proof->req~formalcd-structure~1]
def no_model(-U: Data, -G: Data, +omega: Graph.Shape<U,G>, model: Model.Model<Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Nat,Edge,U,G,shape(),omega,declarations,no_meaning(U,G)>) -> Empty:
  match model:
    case Model.Model{code,valid,holds}:
      holds(Symbol.Total{},Arrow.binding(Nat,Edge,shape(),OrdinaryArrow{}),authored_total())

def edge_index(e: Edge) -> Nat:
  match e:
    case FirstInclusion{}: 0n
    case SecondInclusion{}: 1n
    case OrdinaryArrow{}: 2n
    case BagArrow{}: 3n
    case AuthoredBag{}: 4n

def observed_edge(-code: Graph.Code<Arity.Unary,Unit,Nat,Edge>, result: Graph.EdgeAt(Arity.Unary,Unit,Nat,Edge,Arity.unary(),shape(),code,Unit{})) -> Nat:
  match result:
    case (e,proof): edge_index(e)

def candidate_image(+e: Edge, valid: Graph.Valid(Arity.Unary,Unit,Nat,Edge,Arity.unary(),shape(),candidate(e))) -> Nat:
  match valid:
    case (vertices,edges): observed_edge(candidate(e),edges(Unit{}))

def candidate_vertex(+e: Edge, +v: Arity.Unary, valid: Graph.Valid(Arity.Unary,Unit,Nat,Edge,Arity.unary(),shape(),candidate(e))) -> Nat:
  match valid:
    case (vertices,edges): Fn.observe(Arity.Unary,Nat,Graph.vertex_code(Arity.Unary,Unit,Nat,Edge,candidate(e)),v,vertices)

# [proof->req~formalcd-examples~1]
def repeated_names() -> Name.Same(class_name(1n),class_name(2n)):
  {==}

def inclusion_names() -> (Name.Same(map_name(FirstInclusion{}),Name.inclusion()) & Name.Same(map_name(SecondInclusion{}),Name.inclusion())):
  ({==},{==})

def infinite_names(+n: Nat) -> Name.Same(class_name(1n+n),node_name()):
  {==}

def renamed_shape() -> Graph.Shape<Nat,Edge>:
  Graph.Shape{Fn.Code{e => 1n+source(e)},Fn.Code{e => 1n+target(e)}}

def renamed() -> Graph.Code<Nat,Edge,Nat,Edge>:
  Graph.Code{Fn.Code{n => 1n+n},Fn.identity(Edge)}

def renamed_valid() -> Graph.Valid(Nat,Edge,Nat,Edge,shape(),renamed_shape(),renamed()):
  (n => (1n+n,{==}),e => (e,({==},({==},{==}))))

# [proof->req~formula-translation~1]
def translated(+e: Edge) ->
    &mapped: Edge -> (Fn.At(Edge,Edge,Fn.identity(Edge),e,mapped) &
      Graph.Same(Arity.Unary,Unit,Nat,Edge,
        Graph.compose(Arity.Unary,Unit,Nat,Edge,Nat,Edge,Arrow.binding(Nat,Edge,shape(),e),renamed()),Arrow.binding(Nat,Edge,renamed_shape(),mapped))):
  Arrow.translated(Nat,Edge,Nat,Edge,shape(),renamed_shape(),renamed(),e,renamed_valid())

def metadata_live() -> Metadata.Live(Nat,Edge,Unit,metadata()):
  ((n => (class_name(n),{==}),e => (map_name(e),{==})),(n => (predefined(n),{==}),e => (mode(e),{==})))

# The first two observations execute actual live default binding actions.
def main() -> List<&2,Nat>:
  [candidate_image(OrdinaryArrow{},candidate_valid(OrdinaryArrow{})),
   candidate_image(AuthoredBag{},candidate_valid(AuthoredBag{})),
   candidate_vertex(OrdinaryArrow{},Arity.Source{},candidate_valid(OrdinaryArrow{})),
   candidate_vertex(OrdinaryArrow{},Arity.Target{},candidate_valid(OrdinaryArrow{})),
   String.length(Name.text(Metadata.observe_map(Nat,Edge,Unit,metadata(),metadata_live(),FirstInclusion{}))),String.length(Name.text(Metadata.observe_class(Nat,Edge,Unit,metadata(),metadata_live(),5n)))]
