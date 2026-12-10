import Base
import ./Binding.bend as Binding
import ./Fragment.bend as Fragment
import ./Navigation.bend as Navigation
import ./Compare.bend as Compare
import ../constraint_support/Support.bend as Support
import ../constraint_support/Resolution.bend as Resolution
import ../constraint_typing/Constraint.bend as Constraint
import ../syntax/Context.bend as Context
import ../syntax/Data.bend as Syntax
import ../syntax/Defaults.bend as Defaults
import ../validity/WellFormed.bend as WellFormed
import ../../FormalCD/integer/Integer.bend as Z
import ../../FormalCD/integer/Order.bend as Order
import ../../FormalCD/integer/Realization.bend as R
import ../../FormalCD/integer/Singleton.bend as Singleton
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/functionalkeys/Function.bend as Function
import ../../DPGraph/inclusion/Inclusion.bend as Inclusion
import ../../DPGraph/interpretation/Packet.bend as Packet
import ../../DPGraph/multiplicity/Finite.bend as Finite
import ../../DPGraph/navigation/Image.bend as Image
import ../../DPGraph/navigation/OneSpan.bend as OneSpan
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Bounds

# Concrete Appendix 6 version-navigation fixture and unbounded integer witnesses,
# mirroring Clafer/Constraints/IntegerExamples.lean and
# Clafer/BendConstraintIntegerExamples.lean (SoSyM Appendix 6 PDF p.34).

# ============================================================================
# 1. Ambient universe U = Sum (Fin 5) Int and integer realization (off-domain 99)
# ============================================================================

def U() -> Data:
  Either<&2,&2,Index.At(5n),Z.Integer>

def a0() -> Index.At(5n):
  Index.ZeroIndex{}

def a1() -> Index.At(5n):
  Index.NextIndex{Index.ZeroIndex{}}

def a2() -> Index.At(5n):
  Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}

def a3() -> Index.At(5n):
  Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}

def a4() -> Index.At(5n):
  Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}

def atom(i: Index.At(5n)) -> U():
  Inl{i}

def ecu_obj() -> U():
  atom(a0())

def display_obj() -> U():
  atom(a1())

def ecu_ref_obj() -> U():
  atom(a2())

def display_ref_obj() -> U():
  atom(a3())

def server_ref_obj() -> U():
  atom(a4())

def encode_int(n: Z.Integer) -> U():
  Inr{n}

# Deliberate off-domain sentinel 99: extraction must never decode atoms as 99.
def decode_int(x: U()) -> Z.Integer:
  match x:
    case Inl{a}: Z.Nonnegative{99n}
    case Inr{n}: n

# [impl->req~clafer-integer-extraction~1]
def integers() -> R.Code<U()>:
  R.Code{Fn.Code{encode_int},Fn.Code{decode_int}}

def encode_live() -> Fn.Realizes(Z.Integer,U(),R.encoding(U(),integers())):
  n => (Inr{n},{==})

def decode_live() -> Fn.Realizes(U(),Z.Integer,R.decoding(U(),integers())):
  x => (decode_int(x),{==})

def integers_inverse() -> R.Inverse(U(),integers()):
  n => {==}

# [proof->req~clafer-integer-extraction~1]
def integers_valid() -> R.Valid(U(),integers()):
  ((encode_live(),R.injective(U(),integers(),integers_inverse(),integers_inverse())),
   (decode_live(),integers_inverse()))

# ============================================================================
# 2. Discrimination helpers on U()
# ============================================================================

def is_inr(x: U()) -> Bool:
  match x:
    case Inl{a}: False{}
    case Inr{n}: True{}

def inl_not_inr(-a: Index.At(5n), -n: Z.Integer, eq: {Inl{a} == Inr{n} : U()}) -> Empty:
  Logic.false_true(Equal.cong(U(),Bool,is_inr,Inl{a},Inr{n},eq))

def atom_not_in_domain(+a: Index.At(5n), mem: R.InDomain(U(),integers(),atom(a))) -> Empty:
  match mem:
    case (n,at): inl_not_inr(a,n,at)

def is_one_int(x: U()) -> Bool:
  match x:
    case Inl{a}: False{}
    case Inr{n}:
      match n:
        case Z.Nonnegative{k}: Nat.is_eq(k,1n)
        case Z.Negative{k}: False{}

def one_neq_two(eq: {Inr{Z.Nonnegative{1n}} == Inr{Z.Nonnegative{2n}} : U()}) -> Empty:
  Logic.false_true(Equal.sym(Bool,True{},False{},
    Equal.cong(U(),Bool,is_one_int,Inr{Z.Nonnegative{1n}},Inr{Z.Nonnegative{2n}},eq)))

def is_a1(x: U()) -> Bool:
  match x:
    case Inl{i}: Nat.is_eq(Index.value(5n,i),1n)
    case Inr{n}: False{}

def is_a3(x: U()) -> Bool:
  match x:
    case Inl{i}: Nat.is_eq(Index.value(5n,i),3n)
    case Inr{n}: False{}

def ecu_neq_display(eq: {ecu_obj() == display_obj() : U()}) -> Empty:
  Logic.false_true(Equal.cong(U(),Bool,is_a1,ecu_obj(),display_obj(),eq))

def ecu_ref_neq_display_ref(eq: {ecu_ref_obj() == display_ref_obj() : U()}) -> Empty:
  Logic.false_true(Equal.cong(U(),Bool,is_a3,ecu_ref_obj(),display_ref_obj(),eq))

# ============================================================================
# 3. Six support vertices and their semantic validity
# ============================================================================

def comp_emb(b: Bool) -> U():
  match b:
    case False{}: ecu_obj()
    case True{}: display_obj()

def version_emb(b: Bool) -> U():
  match b:
    case False{}: ecu_ref_obj()
    case True{}: display_ref_obj()

def obj_display() -> Vertex.Code<U()>:
  Singleton.singleton(U(),display_obj())

def obj_ecu() -> Vertex.Code<U()>:
  Singleton.singleton(U(),ecu_obj())

def obj_comp() -> Vertex.Code<U()>:
  Vertex.Code{Bool,Fn.Code{comp_emb}}

def obj_version() -> Vertex.Code<U()>:
  Vertex.Code{Bool,Fn.Code{version_emb}}

def obj_server() -> Vertex.Code<U()>:
  Singleton.singleton(U(),server_ref_obj())

def obj_int() -> Vertex.Code<U()>:
  R.domain(U(),integers())

def comp_emb_inj(+x: Bool, +y: Bool, eq: {comp_emb(x) == comp_emb(y) : U()}) -> {x == y : Bool}:
  match x y:
    case False{} False{}: {==}
    case True{} True{}: {==}
    case False{} True{}: Logic.absurd({False{} == True{} : Bool},ecu_neq_display(eq))
    case True{} False{}:
      Logic.absurd({True{} == False{} : Bool},
        ecu_neq_display(Equal.sym(U(),display_obj(),ecu_obj(),eq)))

def version_emb_inj(+x: Bool, +y: Bool, eq: {version_emb(x) == version_emb(y) : U()}) -> {x == y : Bool}:
  match x y:
    case False{} False{}: {==}
    case True{} True{}: {==}
    case False{} True{}: Logic.absurd({False{} == True{} : Bool},ecu_ref_neq_display_ref(eq))
    case True{} False{}:
      Logic.absurd({True{} == False{} : Bool},
        ecu_ref_neq_display_ref(Equal.sym(U(),display_ref_obj(),ecu_ref_obj(),eq)))

def valid_display() -> Vertex.Valid(U(),obj_display()):
  Singleton.singleton_valid(U(),display_obj())

def valid_ecu() -> Vertex.Valid(U(),obj_ecu()):
  Singleton.singleton_valid(U(),ecu_obj())

def valid_comp() -> Vertex.Valid(U(),obj_comp()):
  Vertex.valid(Bool,U(),Fn.Code{comp_emb},(b => (comp_emb(b),{==}),comp_emb_inj))

def valid_version() -> Vertex.Valid(U(),obj_version()):
  Vertex.valid(Bool,U(),Fn.Code{version_emb},(b => (version_emb(b),{==}),version_emb_inj))

def valid_server() -> Vertex.Valid(U(),obj_server()):
  Singleton.singleton_valid(U(),server_ref_obj())

def valid_int() -> Vertex.Valid(U(),obj_int()):
  R.domain_valid(U(),integers(),integers_valid())

def model_objects() -> Finite.Vec(Vertex.Code<U()>,6n):
  Finite.Cell{obj_display(),
  Finite.Cell{obj_ecu(),
  Finite.Cell{obj_comp(),
  Finite.Cell{obj_version(),
  Finite.Cell{obj_server(),
  Finite.Cell{obj_int(),
  Unit{}}}}}}}

# ============================================================================
# 4. Generic function-span packet edges, validity, 1..1 multiplicity, and image
# ============================================================================

def fn_edge(-s: Vertex.Code<U()>, -t: Vertex.Code<U()>,
    +f: Fn.Code<Vertex.Carrier(U(),s),Vertex.Carrier(U(),t)>) -> Packet.Edge<U(),s,t>:
  Packet.Edge{Vertex.Carrier(U(),s),Vertex.Carrier(U(),s),
    Function.span(Vertex.Carrier(U(),s),Vertex.Carrier(U(),t),f),
    Fn.identity(Vertex.Carrier(U(),s))}

def fn_edge_valid(+s: Vertex.Code<U()>, +t: Vertex.Code<U()>,
    +f: Fn.Code<Vertex.Carrier(U(),s),Vertex.Carrier(U(),t)>,
    sv: Vertex.Valid(U(),s), tv: Vertex.Valid(U(),t),
    live: Fn.Realizes(Vertex.Carrier(U(),s),Vertex.Carrier(U(),t),f)) ->
    Arrow.Valid(U(),Packet.edge(U(),s,t,fn_edge(s,t,f))):
  Arrow.admit(U(),s,t,
    Vertex.Carrier(U(),s),Vertex.Carrier(U(),s),
    Function.span(Vertex.Carrier(U(),s),Vertex.Carrier(U(),t),f),
    Fn.identity(Vertex.Carrier(U(),s)),
    sv,tv,
    Function.valid(Vertex.Carrier(U(),s),Vertex.Carrier(U(),t),f,live))

def fn_edge_inc_unique(-A: Data, -a: A, +x: Vertex.Box<A>, +y: Vertex.Box<A>,
    sx: {Vertex.unbox(A,x) == a : A}, sy: {Vertex.unbox(A,y) == a : A}) ->
    {Vertex.Box{Vertex.unbox(A,x)} == Vertex.Box{Vertex.unbox(A,y)} : Vertex.Box<A>}:
  Equal.cong(A,Vertex.Box<A>,z => Vertex.Box{z},Vertex.unbox(A,x),Vertex.unbox(A,y),
    Equal.trans(A,Vertex.unbox(A,x),a,Vertex.unbox(A,y),sx,Equal.sym(A,Vertex.unbox(A,y),a,sy)))

def fn_edge_one(+s: Vertex.Code<U()>, +t: Vertex.Code<U()>,
    +f: Fn.Code<Vertex.Carrier(U(),s),Vertex.Carrier(U(),t)>) ->
    Navigation.ArrowTargetOne(U(),Packet.edge(U(),s,t,fn_edge(s,t,f))):
  match f:
    case Fn.Code{ff}:
      OneSpan.of_total_single(
        Vertex.Carrier(U(),s),Vertex.Carrier(U(),t),
        Vertex.Box<Vertex.Carrier(U(),s)>,Vertex.Box<Vertex.Carrier(U(),s)>,
        Arrow.wrap_span(Vertex.Carrier(U(),s),Vertex.Carrier(U(),t),Vertex.Carrier(U(),s),
          Function.span(Vertex.Carrier(U(),s),Vertex.Carrier(U(),t),Fn.Code{ff})),
        Arrow.wrap_key(Vertex.Carrier(U(),s),Vertex.Carrier(U(),s),Fn.identity(Vertex.Carrier(U(),s))),
        a => (Vertex.Box{a},{==}),
        x => y => eq =>
          Equal.cong(Vertex.Carrier(U(),s),Vertex.Box<Vertex.Carrier(U(),s)>,
            z => Vertex.Box{z},
            Vertex.unbox(Vertex.Carrier(U(),s),x),
            Vertex.unbox(Vertex.Carrier(U(),s),y),eq))

def arrow_image_singleton(+a: Arrow.Code<U()>,
    valid: Arrow.Valid(U(),a), one: Navigation.ArrowTargetOne(U(),a),
    +u: U(), +y: U(), +path: Navigation.ArrowTraversal(U(),a,u,y)) ->
    Navigation.SamePred(U(),
      z => Navigation.ArrowImage(U(),a,x => {u == x : U()},z),
      z => {y == z : U()}):
  Navigation.same_pred_trans(U(),
    z => Navigation.ArrowImage(U(),a,x => {u == x : U()},z),
    z => Navigation.ArrowImage(U(),a,Image.Singleton(U(),u),z),
    z => {y == z : U()},
    Navigation.navigation_image_congr(U(),a,
      x => {u == x : U()},Image.Singleton(U(),u),
      Navigation.same_pred_singleton_to_image(U(),u)),
    Navigation.arrow_same_pred_from_path(U(),a,valid,one,u,y,path))

# ============================================================================
# 5. Concrete parametric model family model_code(e, d) and model(e, d)
# ============================================================================

def display_inc_fn(x: Vertex.Box<Unit>) -> Vertex.Box<Bool>:
  Vertex.Box{True{}}

def ecu_inc_fn(x: Vertex.Box<Unit>) -> Vertex.Box<Bool>:
  Vertex.Box{False{}}

def to_version_fn(x: Vertex.Box<Bool>) -> Vertex.Box<Bool>:
  x

def from_version_fn(+e: Z.Integer, +d: Z.Integer, x: Vertex.Box<Bool>) -> Vertex.Box<Z.Integer>:
  match x:
    case Vertex.Box{False{}}: Vertex.Box{e}
    case Vertex.Box{True{}}: Vertex.Box{d}

def to_server_fn(x: Vertex.Box<Unit>) -> Vertex.Box<Unit>:
  Vertex.Box{Unit{}}

def from_server_fn(x: Vertex.Box<Unit>) -> Vertex.Box<Unit>:
  Vertex.Box{Unit{}}

def edge_display_inc() -> Packet.Edge<U(),obj_display(),obj_comp()>:
  fn_edge(obj_display(),obj_comp(),Fn.Code{display_inc_fn})

def edge_ecu_inc() -> Packet.Edge<U(),obj_ecu(),obj_comp()>:
  fn_edge(obj_ecu(),obj_comp(),Fn.Code{ecu_inc_fn})

def edge_version_head() -> Packet.Edge<U(),obj_comp(),obj_version()>:
  fn_edge(obj_comp(),obj_version(),Fn.Code{to_version_fn})

def edge_version_dref(+e: Z.Integer, +d: Z.Integer) -> Packet.Edge<U(),obj_version(),obj_int()>:
  fn_edge(obj_version(),obj_int(),Fn.Code{from_version_fn(e,d)})

def edge_server_head() -> Packet.Edge<U(),obj_display(),obj_server()>:
  fn_edge(obj_display(),obj_server(),Fn.Code{to_server_fn})

def edge_server_dref() -> Packet.Edge<U(),obj_server(),obj_ecu()>:
  fn_edge(obj_server(),obj_ecu(),Fn.Code{from_server_fn})

def model_edges(+e: Z.Integer, +d: Z.Integer) ->
    Support.AllD(
      Support.MapRef<6n>,
      r => Binding.EdgeEntry(U(),6n,model_objects(),r),
      Support.maps(Fragment.support())):
  Support.PairD{edge_display_inc(),
  Support.PairD{edge_ecu_inc(),
  Support.PairD{edge_version_head(),
  Support.PairD{edge_version_dref(e,d),
  Support.PairD{edge_server_head(),
  Support.PairD{edge_server_dref(),
  Unit{}}}}}}}

# [impl->req~clafer-version-navigation~1]
def model_code(+e: Z.Integer, +d: Z.Integer) -> Binding.ModelCode<Fragment.support(),U()>:
  Binding.ModelCode{model_objects(),model_edges(e,d)}

def from_version_live(+e: Z.Integer, +d: Z.Integer, +x: Vertex.Box<Bool>) ->
    Fn.RealizationAt(Vertex.Box<Bool>,Vertex.Box<Z.Integer>,Fn.Code{from_version_fn(e,d)},x):
  match x:
    case Vertex.Box{False{}}: (Vertex.Box{e},{==})
    case Vertex.Box{True{}}: (Vertex.Box{d},{==})

def vertices_valid(+e: Z.Integer, +d: Z.Integer) ->
    Binding.VerticesValid(Fragment.support(),U(),model_code(e,d)):
  (valid_display(),
   (valid_ecu(),
    (valid_comp(),
     (valid_version(),
      (valid_server(),
       (valid_int(),Unit{}))))))

def arrows_valid(+e: Z.Integer, +d: Z.Integer) ->
    Binding.ArrowsValid(Fragment.support(),U(),model_code(e,d)):
  (fn_edge_valid(obj_display(),obj_comp(),Fn.Code{display_inc_fn},
     valid_display(),valid_comp(),x => (Vertex.Box{True{}},{==})),
   (fn_edge_valid(obj_ecu(),obj_comp(),Fn.Code{ecu_inc_fn},
      valid_ecu(),valid_comp(),x => (Vertex.Box{False{}},{==})),
    (fn_edge_valid(obj_comp(),obj_version(),Fn.Code{to_version_fn},
       valid_comp(),valid_version(),x => (x,{==})),
     (fn_edge_valid(obj_version(),obj_int(),Fn.Code{from_version_fn(e,d)},
        valid_version(),valid_int(),x => from_version_live(e,d,x)),
      (fn_edge_valid(obj_display(),obj_server(),Fn.Code{to_server_fn},
         valid_display(),valid_server(),x => (Vertex.Box{Unit{}},{==})),
       (fn_edge_valid(obj_server(),obj_ecu(),Fn.Code{from_server_fn},
          valid_server(),valid_ecu(),x => (Vertex.Box{Unit{}},{==})),
        Unit{}))))))

def nat_to_vertex(k: Nat) -> Index.At(6n):
  match k:
    case 5n: Fragment.v_display()
    case 4n: Fragment.v_ecu()
    case 2n: Fragment.v_comp()
    case 3n: Fragment.v_version()
    case 6n: Fragment.v_server()
    case 1n: Fragment.v_int()
    case _: Fragment.v_display()

def decl_id_to_vertex(id: Context.DeclId) -> Index.At(6n):
  match id:
    case Context.DeclId{k}: nat_to_vertex(k)

def inv_class_id(+x: Index.At(6n)) ->
    {decl_id_to_vertex(Support.class_id(Fragment.support(),x)) == x : Index.At(6n)}:
  match x:
    case Index.ZeroIndex{}: {==}
    case Index.NextIndex{Index.ZeroIndex{}}: {==}
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}: {==}
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}: {==}
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}: {==}
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}: {==}
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}}:
      Index.absurd({decl_id_to_vertex(Support.class_id(Fragment.support(),x)) == x : Index.At(6n)},emp)

def vertex_eq_of_id_eq(+x: Index.At(6n), +y: Index.At(6n),
    eq: {Support.class_id(Fragment.support(),x) == Support.class_id(Fragment.support(),y) : Context.DeclId}) ->
    {x == y : Index.At(6n)}:
  Equal.trans(Index.At(6n),x,decl_id_to_vertex(Support.class_id(Fragment.support(),x)),y,
    Equal.sym(Index.At(6n),decl_id_to_vertex(Support.class_id(Fragment.support(),x)),x,inv_class_id(x)),
    Equal.trans(Index.At(6n),
      decl_id_to_vertex(Support.class_id(Fragment.support(),x)),
      decl_id_to_vertex(Support.class_id(Fragment.support(),y)),
      y,
      Equal.cong(Context.DeclId,Index.At(6n),decl_id_to_vertex,
        Support.class_id(Fragment.support(),x),Support.class_id(Fragment.support(),y),eq),
      inv_class_id(y)))

def same_extent_of_vertex_eq(+e: Z.Integer, +d: Z.Integer, +x: Index.At(6n), +y: Index.At(6n),
    eq: {x == y : Index.At(6n)}) ->
    Vertex.SameExtent(U(),
      Binding.obj_at(Fragment.support(),U(),model_code(e,d),x),
      Binding.obj_at(Fragment.support(),U(),model_code(e,d),y)):
  %eq : Vertex.SameExtent(U(),
    Binding.obj_at(Fragment.support(),U(),model_code(e,d),x),
    Binding.obj_at(Fragment.support(),U(),model_code(e,d),_))
  Vertex.refl(U(),Binding.obj_at(Fragment.support(),U(),model_code(e,d),x))

def same_id_proof(+e: Z.Integer, +d: Z.Integer) ->
    Binding.SameId(Fragment.support(),U(),model_code(e,d)):
  x => y => eq => same_extent_of_vertex_eq(e,d,x,y,vertex_eq_of_id_eq(x,y,eq))

def inc_display() -> Binding.EdgeInclusion(U(),obj_display(),obj_comp(),edge_display_inc()):
  a => Inclusion.At{Vertex.Box{a},Vertex.Box{True{}},{==},{==},{==},
    x => y => sx => sy => fn_edge_inc_unique(Vertex.Box<Unit>,a,x,y,sx,sy)}

def inc_ecu() -> Binding.EdgeInclusion(U(),obj_ecu(),obj_comp(),edge_ecu_inc()):
  a => Inclusion.At{Vertex.Box{a},Vertex.Box{False{}},{==},{==},{==},
    x => y => sx => sy => fn_edge_inc_unique(Vertex.Box<Unit>,a,x,y,sx,sy)}

def inclusions_proof(+e: Z.Integer, +d: Z.Integer) ->
    Binding.Inclusions(Fragment.support(),U(),model_code(e,d)):
  (inc_display(),(inc_ecu(),(Unit{},(Unit{},(Unit{},(Unit{},Unit{}))))))

def integer_domains_proof(+e: Z.Integer, +d: Z.Integer) ->
    Binding.IntegerDomains(Fragment.support(),U(),integers(),model_code(e,d)):
  (Unit{},(Unit{},(Unit{},(Unit{},(Unit{},(Vertex.refl(U(),obj_int()),Unit{}))))))

# [proof->req~clafer-integer-extraction~1]
def binding(+e: Z.Integer, +d: Z.Integer) ->
    Binding.IntegerBinding<Fragment.support(),U(),integers(),model_code(e,d)>:
  Binding.IntegerBinding{
    integers_valid(),
    (vertices_valid(e,d),arrows_valid(e,d)),
    same_id_proof(e,d),
    inclusions_proof(e,d),
    integer_domains_proof(e,d)}

# [proof->req~clafer-version-navigation~1]
def model(+e: Z.Integer, +d: Z.Integer) -> Navigation.Model<U(),integers(),model_code(e,d)>:
  Navigation.Model{
    binding(e,d),
    fn_edge_one(obj_comp(),obj_version(),Fn.Code{to_version_fn}),
    fn_edge_one(obj_version(),obj_int(),Fn.Code{from_version_fn(e,d)}),
    fn_edge_one(obj_display(),obj_server(),Fn.Code{to_server_fn}),
    fn_edge_one(obj_server(),obj_ecu(),Fn.Code{from_server_fn})}

# ============================================================================
# 6. Navigation image computations and parametric comparison theorem
# ============================================================================

def valid_edge_version_head() ->
    Arrow.Valid(U(),Packet.edge(U(),obj_comp(),obj_version(),edge_version_head())):
  fn_edge_valid(obj_comp(),obj_version(),Fn.Code{to_version_fn},
    valid_comp(),valid_version(),x => (x,{==}))

def valid_edge_version_dref(+e: Z.Integer, +d: Z.Integer) ->
    Arrow.Valid(U(),Packet.edge(U(),obj_version(),obj_int(),edge_version_dref(e,d))):
  fn_edge_valid(obj_version(),obj_int(),Fn.Code{from_version_fn(e,d)},
    valid_version(),valid_int(),x => from_version_live(e,d,x))

def valid_edge_server_head() ->
    Arrow.Valid(U(),Packet.edge(U(),obj_display(),obj_server(),edge_server_head())):
  fn_edge_valid(obj_display(),obj_server(),Fn.Code{to_server_fn},
    valid_display(),valid_server(),x => (Vertex.Box{Unit{}},{==}))

def valid_edge_server_dref() ->
    Arrow.Valid(U(),Packet.edge(U(),obj_server(),obj_ecu(),edge_server_dref())):
  fn_edge_valid(obj_server(),obj_ecu(),Fn.Code{from_server_fn},
    valid_server(),valid_ecu(),x => (Vertex.Box{Unit{}},{==}))

def display_version_head_same(+e: Z.Integer, +d: Z.Integer) ->
    Navigation.SamePred(U(),
      z => Navigation.ArrowImage(U(),
        Binding.arrow_at(Fragment.support(),U(),model_code(e,d),Fragment.e_version_head()),
        x => {display_obj() == x : U()},z),
      z => {display_ref_obj() == z : U()}):
  arrow_image_singleton(
    Binding.arrow_at(Fragment.support(),U(),model_code(e,d),Fragment.e_version_head()),
    valid_edge_version_head(),
    fn_edge_one(obj_comp(),obj_version(),Fn.Code{to_version_fn}),
    display_obj(),display_ref_obj(),
    Image.Traversal{Vertex.Box{Vertex.Box{True{}}},Vertex.Box{True{}},Vertex.Box{True{}},{==},{==},{==},{==}})

def display_version_dref_same(+e: Z.Integer, +d: Z.Integer) ->
    Navigation.SamePred(U(),
      z => Navigation.ArrowImage(U(),
        Binding.arrow_at(Fragment.support(),U(),model_code(e,d),Fragment.e_version_dref()),
        x => {display_ref_obj() == x : U()},z),
      Navigation.EncodedPred(U(),integers(),d)):
  arrow_image_singleton(
    Binding.arrow_at(Fragment.support(),U(),model_code(e,d),Fragment.e_version_dref()),
    valid_edge_version_dref(e,d),
    fn_edge_one(obj_version(),obj_int(),Fn.Code{from_version_fn(e,d)}),
    display_ref_obj(),Inr{d},
    Image.Traversal{Vertex.Box{Vertex.Box{True{}}},Vertex.Box{True{}},Vertex.Box{d},{==},{==},{==},{==}})

def display_objects(+e: Z.Integer, +d: Z.Integer) ->
    Navigation.SamePred(U(),
      Navigation.display_version_objects(U(),model_code(e,d),display_obj()),
      Navigation.EncodedPred(U(),integers(),d)):
  Navigation.same_pred_trans(U(),
    Navigation.display_version_objects(U(),model_code(e,d),display_obj()),
    z => Navigation.ArrowImage(U(),
      Binding.arrow_at(Fragment.support(),U(),model_code(e,d),Fragment.e_version_dref()),
      x => {display_ref_obj() == x : U()},z),
    Navigation.EncodedPred(U(),integers(),d),
    Navigation.navigation_image_congr(U(),
      Binding.arrow_at(Fragment.support(),U(),model_code(e,d),Fragment.e_version_dref()),
      w => Navigation.ArrowImage(U(),
        Binding.arrow_at(Fragment.support(),U(),model_code(e,d),Fragment.e_version_head()),
        x => {display_obj() == x : U()},w),
      x => {display_ref_obj() == x : U()},
      display_version_head_same(e,d)),
    display_version_dref_same(e,d))

def display_extracts(+e: Z.Integer, +d: Z.Integer) ->
    Navigation.PredExtracts(U(),integers(),
      Navigation.display_version_objects(U(),model_code(e,d),display_obj()),d):
  (display_objects(e,d),display_objects(e,d))

def server_head_same(+e: Z.Integer, +d: Z.Integer) ->
    Navigation.SamePred(U(),
      z => Navigation.ArrowImage(U(),
        Binding.arrow_at(Fragment.support(),U(),model_code(e,d),Fragment.e_server_head()),
        x => {display_obj() == x : U()},z),
      z => {server_ref_obj() == z : U()}):
  arrow_image_singleton(
    Binding.arrow_at(Fragment.support(),U(),model_code(e,d),Fragment.e_server_head()),
    valid_edge_server_head(),
    fn_edge_one(obj_display(),obj_server(),Fn.Code{to_server_fn}),
    display_obj(),server_ref_obj(),
    Image.Traversal{Vertex.Box{Vertex.Box{Unit{}}},Vertex.Box{Unit{}},Vertex.Box{Unit{}},{==},{==},{==},{==}})

def server_dref_same(+e: Z.Integer, +d: Z.Integer) ->
    Navigation.SamePred(U(),
      z => Navigation.ArrowImage(U(),
        Binding.arrow_at(Fragment.support(),U(),model_code(e,d),Fragment.e_server_dref()),
        x => {server_ref_obj() == x : U()},z),
      z => {ecu_obj() == z : U()}):
  arrow_image_singleton(
    Binding.arrow_at(Fragment.support(),U(),model_code(e,d),Fragment.e_server_dref()),
    valid_edge_server_dref(),
    fn_edge_one(obj_server(),obj_ecu(),Fn.Code{from_server_fn}),
    server_ref_obj(),ecu_obj(),
    Image.Traversal{Vertex.Box{Vertex.Box{Unit{}}},Vertex.Box{Unit{}},Vertex.Box{Unit{}},{==},{==},{==},{==}})

def server_objects_same(+e: Z.Integer, +d: Z.Integer) ->
    Navigation.SamePred(U(),
      Navigation.server_objects(U(),model_code(e,d),x => {display_obj() == x : U()}),
      z => {ecu_obj() == z : U()}):
  Navigation.same_pred_trans(U(),
    Navigation.server_objects(U(),model_code(e,d),x => {display_obj() == x : U()}),
    z => Navigation.ArrowImage(U(),
      Binding.arrow_at(Fragment.support(),U(),model_code(e,d),Fragment.e_server_dref()),
      x => {server_ref_obj() == x : U()},z),
    z => {ecu_obj() == z : U()},
    Navigation.navigation_image_congr(U(),
      Binding.arrow_at(Fragment.support(),U(),model_code(e,d),Fragment.e_server_dref()),
      w => Navigation.ArrowImage(U(),
        Binding.arrow_at(Fragment.support(),U(),model_code(e,d),Fragment.e_server_head()),
        x => {display_obj() == x : U()},w),
      x => {server_ref_obj() == x : U()},
      server_head_same(e,d)),
    server_dref_same(e,d))

def ecu_version_head_same(+e: Z.Integer, +d: Z.Integer) ->
    Navigation.SamePred(U(),
      z => Navigation.ArrowImage(U(),
        Binding.arrow_at(Fragment.support(),U(),model_code(e,d),Fragment.e_version_head()),
        x => {ecu_obj() == x : U()},z),
      z => {ecu_ref_obj() == z : U()}):
  arrow_image_singleton(
    Binding.arrow_at(Fragment.support(),U(),model_code(e,d),Fragment.e_version_head()),
    valid_edge_version_head(),
    fn_edge_one(obj_comp(),obj_version(),Fn.Code{to_version_fn}),
    ecu_obj(),ecu_ref_obj(),
    Image.Traversal{Vertex.Box{Vertex.Box{False{}}},Vertex.Box{False{}},Vertex.Box{False{}},{==},{==},{==},{==}})

def ecu_version_dref_same(+e: Z.Integer, +d: Z.Integer) ->
    Navigation.SamePred(U(),
      z => Navigation.ArrowImage(U(),
        Binding.arrow_at(Fragment.support(),U(),model_code(e,d),Fragment.e_version_dref()),
        x => {ecu_ref_obj() == x : U()},z),
      Navigation.EncodedPred(U(),integers(),e)):
  arrow_image_singleton(
    Binding.arrow_at(Fragment.support(),U(),model_code(e,d),Fragment.e_version_dref()),
    valid_edge_version_dref(e,d),
    fn_edge_one(obj_version(),obj_int(),Fn.Code{from_version_fn(e,d)}),
    ecu_ref_obj(),Inr{e},
    Image.Traversal{Vertex.Box{Vertex.Box{False{}}},Vertex.Box{False{}},Vertex.Box{e},{==},{==},{==},{==}})

def server_version_head_same(+e: Z.Integer, +d: Z.Integer) ->
    Navigation.SamePred(U(),
      w => Navigation.ArrowImage(U(),
        Binding.arrow_at(Fragment.support(),U(),model_code(e,d),Fragment.e_version_head()),
        Navigation.server_objects(U(),model_code(e,d),x => {display_obj() == x : U()}),w),
      w => {ecu_ref_obj() == w : U()}):
  Navigation.same_pred_trans(U(),
    w => Navigation.ArrowImage(U(),
      Binding.arrow_at(Fragment.support(),U(),model_code(e,d),Fragment.e_version_head()),
      Navigation.server_objects(U(),model_code(e,d),x => {display_obj() == x : U()}),w),
    w => Navigation.ArrowImage(U(),
      Binding.arrow_at(Fragment.support(),U(),model_code(e,d),Fragment.e_version_head()),
      x => {ecu_obj() == x : U()},w),
    w => {ecu_ref_obj() == w : U()},
    Navigation.navigation_image_congr(U(),
      Binding.arrow_at(Fragment.support(),U(),model_code(e,d),Fragment.e_version_head()),
      Navigation.server_objects(U(),model_code(e,d),x => {display_obj() == x : U()}),
      x => {ecu_obj() == x : U()},
      server_objects_same(e,d)),
    ecu_version_head_same(e,d))

# [proof->req~clafer-version-navigation~1]
def server_version_objects(+e: Z.Integer, +d: Z.Integer) ->
    Navigation.SamePred(U(),
      Navigation.server_version_objects(U(),model_code(e,d),display_obj()),
      Navigation.EncodedPred(U(),integers(),e)):
  Navigation.same_pred_trans(U(),
    Navigation.server_version_objects(U(),model_code(e,d),display_obj()),
    z => Navigation.ArrowImage(U(),
      Binding.arrow_at(Fragment.support(),U(),model_code(e,d),Fragment.e_version_dref()),
      x => {ecu_ref_obj() == x : U()},z),
    Navigation.EncodedPred(U(),integers(),e),
    Navigation.navigation_image_congr(U(),
      Binding.arrow_at(Fragment.support(),U(),model_code(e,d),Fragment.e_version_dref()),
      w => Navigation.ArrowImage(U(),
        Binding.arrow_at(Fragment.support(),U(),model_code(e,d),Fragment.e_version_head()),
        Navigation.server_objects(U(),model_code(e,d),x => {display_obj() == x : U()}),w),
      x => {ecu_ref_obj() == x : U()},
      server_version_head_same(e,d)),
    ecu_version_dref_same(e,d))

def server_extracts(+e: Z.Integer, +d: Z.Integer) ->
    Navigation.PredExtracts(U(),integers(),
      Navigation.server_version_objects(U(),model_code(e,d),display_obj()),e):
  (server_version_objects(e,d),server_version_objects(e,d))

# [proof->req~clafer-version-navigation~1]
def comparison_value(+e: Z.Integer, +d: Z.Integer) ->
    Compare.CompareVersionsValid(U(),integers(),
      Navigation.display_version_objects(U(),model_code(e,d),display_obj()),
      Navigation.server_version_objects(U(),model_code(e,d),display_obj()),
      Some{Order.compare(e,d)}):
  Compare.compare_versions_encoded(U(),integers(),
    Navigation.display_version_objects(U(),model_code(e,d),display_obj()),
    Navigation.server_version_objects(U(),model_code(e,d),display_obj()),
    d,e,display_extracts(e,d),server_extracts(e,d))

# ============================================================================
# 7. Fragment validity bundle and concrete version witnesses (Slots 1–5)
# ============================================================================

def FragmentValid() -> Type:
  WellFormed.WellFormed<Fragment.fragment()> &
  (({Syntax.effective_multiplicity(Syntax.multiplicity(Fragment.version_decl())) == Defaults.one() : Bounds.Range} &
    {Syntax.effective_multiplicity(Syntax.multiplicity(Fragment.server_decl())) == Defaults.one() : Bounds.Range}) &
   (Resolution.Resolved<Fragment.fragment(),Fragment.support()> &
    Constraint.Input<Fragment.fragment(),Fragment.constraint(),Fragment.boundary()>))

# [proof->req~clafer-version-navigation~1]
def fragment_valid() -> FragmentValid():
  (Fragment.fragment_well_formed(),
   (Fragment.default_multiplicities(),
    (Fragment.support_resolved(),
     Fragment.constraint_input())))

# [proof->req~clafer-version-navigation~1]
def greater_true() ->
    Compare.CompareVersionsValid(U(),integers(),
      Navigation.display_version_objects(U(),model_code(Z.Nonnegative{2n},Z.Nonnegative{3n}),display_obj()),
      Navigation.server_version_objects(U(),model_code(Z.Nonnegative{2n},Z.Nonnegative{3n}),display_obj()),
      Some{True{}}):
  comparison_value(Z.Nonnegative{2n},Z.Nonnegative{3n})

# [proof->req~clafer-version-navigation~1]
def equal_true() ->
    Compare.CompareVersionsValid(U(),integers(),
      Navigation.display_version_objects(U(),model_code(Z.Nonnegative{2n},Z.Nonnegative{2n}),display_obj()),
      Navigation.server_version_objects(U(),model_code(Z.Nonnegative{2n},Z.Nonnegative{2n}),display_obj()),
      Some{True{}}):
  comparison_value(Z.Nonnegative{2n},Z.Nonnegative{2n})

# [proof->req~clafer-version-navigation~1]
def lower_false() ->
    Compare.CompareVersionsValid(U(),integers(),
      Navigation.display_version_objects(U(),model_code(Z.Nonnegative{3n},Z.Nonnegative{2n}),display_obj()),
      Navigation.server_version_objects(U(),model_code(Z.Nonnegative{3n},Z.Nonnegative{2n}),display_obj()),
      Some{False{}}):
  comparison_value(Z.Nonnegative{3n},Z.Nonnegative{2n})

# Unbounded integer navigation: every n : Z.Integer (including arbitrarily
# negative values) evaluates e = n, d = n to Some{True{}}.
# [proof->req~clafer-version-navigation~1]
def negative_unbounded(+n: Z.Integer) ->
    Compare.CompareVersionsValid(U(),integers(),
      Navigation.display_version_objects(U(),model_code(n,n),display_obj()),
      Navigation.server_version_objects(U(),model_code(n,n),display_obj()),
      Some{True{}}):
  (n,(n,(display_extracts(n,n),(server_extracts(n,n),Order.complete(n,n,Order.refl(n))))))

# Concrete negative witness at -5 (Negative{4n} denotes -(4+1) = -5).
# [proof->req~clafer-version-navigation~1]
def negative_five_true() ->
    Compare.CompareVersionsValid(U(),integers(),
      Navigation.display_version_objects(U(),model_code(Z.Negative{4n},Z.Negative{4n}),display_obj()),
      Navigation.server_version_objects(U(),model_code(Z.Negative{4n},Z.Negative{4n}),display_obj()),
      Some{True{}}):
  negative_unbounded(Z.Negative{4n})

# ============================================================================
# 8. Display & server rejection witnesses and forged primitive (Slots 6–13)
# ============================================================================

def TwoInts(x: U()) -> Type:
  Either<&2,&2,{Inr{Z.Nonnegative{1n}} == x : U()},{Inr{Z.Nonnegative{2n}} == x : U()}>

def WrongAtom(x: U()) -> Type:
  {ecu_obj() == x : U()}

def arrow_image_empty(+a: Arrow.Code<U()>, +y: U(),
    img: Navigation.ArrowImage(U(),a,Image.EmptySet(U()),y)) -> Empty:
  Image.empty(U(),
    Vertex.Carrier(U(),Arrow.source(U(),a)),
    Vertex.Carrier(U(),Arrow.target(U(),a)),
    Arrow.Head(U(),a),
    Arrow.span(U(),a),
    Vertex.embedding(U(),Arrow.source(U(),a)),
    Vertex.embedding(U(),Arrow.target(U(),a)),
    y,img)

def empty_navigation_empty(+e: Z.Integer, +d: Z.Integer, +z: U(),
    img: Navigation.version_objects(U(),model_code(e,d),Image.EmptySet(U()),z)) -> Empty:
  arrow_image_empty(
    Binding.arrow_at(Fragment.support(),U(),model_code(e,d),Fragment.e_version_dref()),
    z,
    Navigation.arrow_image_map(U(),
      Binding.arrow_at(Fragment.support(),U(),model_code(e,d),Fragment.e_version_dref()),
      w => Navigation.ArrowImage(U(),
        Binding.arrow_at(Fragment.support(),U(),model_code(e,d),Fragment.e_version_head()),
        Image.EmptySet(U()),w),
      Image.EmptySet(U()),
      w => img1 => arrow_image_empty(
        Binding.arrow_at(Fragment.support(),U(),model_code(e,d),Fragment.e_version_head()),
        w,img1),
      z,img))

# [proof->req~clafer-integer-extraction~1]
def empty_display_none() -> Navigation.PredResult(U(),integers(),Image.EmptySet(U()),None{}):
  Navigation.pred_none_of_empty(U(),integers(),Image.EmptySet(U()),encode_live(),x => emp => emp)

# [proof->req~clafer-integer-extraction~1]
def empty_navigation_none(+e: Z.Integer, +d: Z.Integer) ->
    Navigation.PredResult(U(),integers(),
      Navigation.version_objects(U(),model_code(e,d),Image.EmptySet(U())),None{}):
  Navigation.pred_none_of_empty(U(),integers(),
    Navigation.version_objects(U(),model_code(e,d),Image.EmptySet(U())),
    encode_live(),empty_navigation_empty(e,d))

# [proof->req~clafer-integer-extraction~1]
def multiple_display_none() -> Navigation.PredResult(U(),integers(),TwoInts,None{}):
  Navigation.pred_none_of_multiple(U(),integers(),TwoInts,
    Inr{Z.Nonnegative{1n}},Inr{Z.Nonnegative{2n}},Inl{{==}},Inr{{==}},one_neq_two)

# Proves off-domain decode_int(Inl{a0}) = 99 is never extracted.
# [proof->req~clafer-integer-extraction~1]
def wrong_domain_display_none() -> Navigation.PredResult(U(),integers(),WrongAtom,None{}):
  Navigation.pred_none_of_wrong_domain(U(),integers(),WrongAtom,
    ecu_obj(),{==},atom_not_in_domain(a0()))

# [proof->req~clafer-version-navigation~1]
def empty_server_none() ->
    Compare.CompareVersionsValid(U(),integers(),
      Navigation.EncodedPred(U(),integers(),Z.Nonnegative{3n}),
      Image.EmptySet(U()),None{}):
  Compare.compare_versions_none_right(U(),integers(),
    Navigation.EncodedPred(U(),integers(),Z.Nonnegative{3n}),
    Image.EmptySet(U()),empty_display_none())

# [proof->req~clafer-version-navigation~1]
def multiple_server_none() ->
    Compare.CompareVersionsValid(U(),integers(),
      Navigation.EncodedPred(U(),integers(),Z.Nonnegative{3n}),
      TwoInts,None{}):
  Compare.compare_versions_none_right(U(),integers(),
    Navigation.EncodedPred(U(),integers(),Z.Nonnegative{3n}),
    TwoInts,multiple_display_none())

# [proof->req~clafer-version-navigation~1]
def wrong_domain_server_none() ->
    Compare.CompareVersionsValid(U(),integers(),
      Navigation.EncodedPred(U(),integers(),Z.Nonnegative{3n}),
      WrongAtom,None{}):
  Compare.compare_versions_none_right(U(),integers(),
    Navigation.EncodedPred(U(),integers(),Z.Nonnegative{3n}),
    WrongAtom,wrong_domain_display_none())

# [proof->req~clafer-integer-extraction~1]
def forged_primitive_rejected(+r: Resolution.Resolved<Fragment.fragment(),Fragment.bad_support()>) -> Empty:
  Fragment.forged_primitive_rejected(r)
