import Base
import ./Admissible.bend as Adm
import ./Bridge.bend as Bridge
import ./Source.bend as Source
import ./Candidate.bend as Candidate
import ../inherited_realization/Core.bend as InhCore
import ../inherited_realization/Local.bend as InhLocal
import ../inherited_realization/Views.bend as Views
import ../compile_groups/Support.bend as GroupSupport
import ../compile_groups/Semantics.bend as GroupSemantics
import ../compile_basic/Binding.bend as CompileBinding
import ../compile_structure/Input.bend as CompileInput
import ../compile_structure/Family.bend as CompileFamily
import ../structural_semantics/Core.bend as EffCore
import ../structural_semantics/Structural.bend as Structural
import ../structural_semantics/AbstractMultiplicity.bend as AbstractMultiplicity
import ../structural_semantics/Interpret.bend as Interpret
import ../structural_semantics/Bridge.bend as StructBridge
import ../constraint_denotation/Arith.bend as Arith
import ../constraint_denotation/Collection.bend as Collection
import ../constraint_denotation/Denotation.bend as Denotation
import ../constraint_denotation/Environment.bend as Env
import ../constraint_integer/Binding.bend as Binding
import ../constraint_integer/Navigation.bend as Navigation
import ../constraint_predicates/Invariance.bend as Invariance
import ../constraint_predicates/Predicate.bend as Predicate
import ../constraint_support/Support.bend as Support
import ../constraint_typing/Constraint.bend as Constraint
import ../mcs_family/Reference.bend as FamilyRef
import ../shape/Roles.bend as ShapeRoles
import ../syntax/Data.bend as Syntax
import ../syntax/Defaults.bend as Defaults
import ../syntax/Traversal.bend as Traversal
import ../validity/Occurrence.bend as Occurrence
import ../../FormalCD/integer/Integer.bend as Z
import ../../FormalCD/integer/Realization.bend as R
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/admitted/Pair.bend as Pair
import ../../DPGraph/admitted/Span.bend as Ends
import ../../DPGraph/inclusion/Ambient.bend as Ambient
import ../../DPGraph/isomorphism/Iso.bend as Iso
import ../../DPGraph/multiplicity/Batch.bend as Batch
import ../../DPGraph/multiplicity/BatchedIso.bend as BatchedIso
import ../../DPGraph/multiplicity/Embedding.bend as Embedding
import ../../DPGraph/multiplicity/Finite.bend as Finite
import ../../DPGraph/multiplicity/Range.bend as Range
import ../../DPGraph/navigation/Image.bend as Image
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/span/Span.bend as Raw
import ../../DPGraph/support/Core.bend as Key

# Kernel-checked positive & negative witnesses for #390
# (req~clafer-constraint-preservation~1), mirroring
# Clafer.BendCompileConstraintMeaningExamples across:
# - 4-declaration Selected AST (`Sing`, `int`, `Item`, `Base`) with unique
#   authored constraint `q0` (`some (this . e_head0)`) on `Sing`,
# - parametric candidate `Candidate.config(include_item)` over the all-integer
#   universe `Candidate.U_of(include_item)`, and
# - fixed inadmissible witness `Candidate.bad_int_config()` (empty `d_int`).

# ============================================================================
# Section 1: Self-Contained Vertex, Member, Pair, Origin & Range Helpers
# ============================================================================

def with_pair_type(-A: Type, -B: Type, -R: Type, p: A & B, k: A -> B -> R) -> R:
  match p:
    case (a,b): k(a,b)

def with_member_poly(-U: Data, +v: Vertex.Code<U>, +u: U, -R: Type,
    mem: Structural.Member<U,v,u>,
    k: @+elem: Vertex.Carrier(U,v) ->
       Ambient.Equal(Vertex.Carrier(U,v),U,U,Vertex.embedding(U,v),Fn.identity(U),elem,u) -> R) -> R:
  match mem:
    case Structural.Member{elem,owned}: k(elem,owned)

def box_unit_eq(+x: Vertex.Box<Unit>, +y: Vertex.Box<Unit>) -> {x == y : Vertex.Box<Unit>}:
  match x y:
    case Vertex.Box{Unit{}} Vertex.Box{Unit{}}: {==}

def singleton_real_at(-A: Data, +a: A, +bx: Vertex.Box<Unit>) ->
    Fn.RealizationAt(Vertex.Box<Unit>,A,Vertex.embedding(A,Candidate.singleton_vcode(A,a)),bx):
  match bx:
    case Vertex.Box{u}:
      match u:
        case Unit{}: (a,{==})

def singleton_vertex_valid(-A: Data, +a: A) -> Vertex.Valid(A,Candidate.singleton_vcode(A,a)):
  (bx => singleton_real_at(A,a,bx),
   bx => by => same => box_unit_eq(bx,by))

def empty_vertex_valid(-A: Data) -> Vertex.Valid(A,Candidate.empty_vcode(A)):
  (bx => Index.absurd(Fn.RealizationAt(Vertex.Box<Empty>,A,Vertex.embedding(A,Candidate.empty_vcode(A)),bx),Vertex.unbox(Empty,bx)),
   bx => by => same => Index.absurd({bx == by : Vertex.Box<Empty>},Vertex.unbox(Empty,bx)))

def int_domain_vertex_valid(+b: Bool) ->
    Vertex.Valid(Candidate.U_of(b),R.domain(Candidate.U_of(b),Candidate.integers_of(b))):
  Vertex.valid(Z.Integer,Candidate.U_of(b),Fn.Code{Candidate.encode_int_of(b)},
    (Candidate.encode_live_of(b),Candidate.inr_inj_of(b)))

def singleton_member(-A: Data, +a: A) -> Structural.Member<A,Candidate.singleton_vcode(A,a),a>:
  Structural.Member{Vertex.Box{Unit{}},{==}}

def singleton_member_eq_box(-A: Data, +a: A, +x: A, +bx: Vertex.Box<Unit>,
    owned: {Candidate.const_unit(A,a,Vertex.unbox(Unit,bx)) == x : A}) -> {a == x : A}:
  match bx:
    case Vertex.Box{u}:
      match u:
        case Unit{}: owned

def singleton_member_eq(-A: Data, +a: A, +x: A,
    mem: Structural.Member<A,Candidate.singleton_vcode(A,a),x>) -> {a == x : A}:
  with_member_poly(A,Candidate.singleton_vcode(A,a),x,{a == x : A},mem,
    bx => owned => singleton_member_eq_box(A,a,x,bx,owned))

def empty_member_absurd(-A: Data, -R: Type, +x: A,
    mem: Structural.Member<A,Candidate.empty_vcode(A),x>) -> R:
  with_member_poly(A,Candidate.empty_vcode(A),x,R,mem,
    bx => owned => Index.absurd(R,Vertex.unbox(Empty,bx)))

def pair_eq_left(-A: Data, -B: Data, +a1: A, +b1: B, +a2: A, +b2: B,
    eq: {Pair.LinkPair{a1,b1} == Pair.LinkPair{a2,b2} : Pair.LinkPair<A,B>}) -> {a1 == a2 : A}:
  Equal.cong(Pair.LinkPair<A,B>,A,Pair.left(A,B),Pair.LinkPair{a1,b1},Pair.LinkPair{a2,b2},eq)

def pair_eq_right(-A: Data, -B: Data, +a1: A, +b1: B, +a2: A, +b2: B,
    eq: {Pair.LinkPair{a1,b1} == Pair.LinkPair{a2,b2} : Pair.LinkPair<A,B>}) -> {b1 == b2 : B}:
  Equal.cong(Pair.LinkPair<A,B>,B,Pair.right(A,B),Pair.LinkPair{a1,b1},Pair.LinkPair{a2,b2},eq)

def pair_split_eqs(-A: Data, -B: Data, +a0: A, +b0: B, -p: Pair.LinkPair<A,B>,
    eq: {Pair.LinkPair{a0,b0} == p : Pair.LinkPair<A,B>}) ->
    ({a0 == Pair.left(A,B,p) : A} & {b0 == Pair.right(A,B,p) : B}):
  %eq : ({a0 == Pair.left(A,B,_) : A} & {b0 == Pair.right(A,B,_) : B})
  ({==},{==})

def singleton_pair_member_eqs(-A: Data, -B: Data, +a0: A, +b0: B, +a: A, +b: B,
    mem: Structural.Member<Pair.LinkPair<A,B>,Candidate.singleton_vcode(Pair.LinkPair<A,B>,Pair.LinkPair{a0,b0}),Pair.LinkPair{a,b}>) ->
    ({a0 == a : A} & {b0 == b : B}):
  pair_split_eqs(A,B,a0,b0,Pair.LinkPair{a,b},
    singleton_member_eq(Pair.LinkPair<A,B>,Pair.LinkPair{a0,b0},Pair.LinkPair{a,b},mem))

def idx_eq_absurd(+n: Nat, +u1: Index.At(n), +u2: Index.At(n),
    hneq: {EffCore.idx_eq(n,u1,u2) == False{} : Bool},
    eq: {u1 == u2 : Index.At(n)}) -> Empty:
  Logic.false_true(Equal.trans(Bool,False{},EffCore.idx_eq(n,u1,u2),True{},
    Equal.sym(Bool,EffCore.idx_eq(n,u1,u2),False{},hneq),
    EffCore.idx_eq_complete(n,u1,u2,eq)))

def basic_not_refset(-R: Type,
    hk: {Syntax.Basic{} == Syntax.ReferenceSet{} : Syntax.DeclKind}) -> R:
  Index.absurd(R,Logic.false_true(Equal.cong(Syntax.DeclKind,Bool,ShapeRoles.reference,
    Syntax.Basic{},Syntax.ReferenceSet{},hk)))

def is_primitive_origin(o: Syntax.Origin) -> Bool:
  match o:
    case Syntax.SyntheticRoot{}: False{}
    case Syntax.Primitive{d}: True{}
    case Syntax.User{}: False{}

def non_prim_origin_absurd(-R: Type, +o: Syntax.Origin,
    hf: {is_primitive_origin(o) == False{} : Bool},
    hp: {o == Syntax.Primitive{Syntax.IntDomain{}} : Syntax.Origin}) -> R:
  Index.absurd(R,Logic.false_true(
    Equal.trans(Bool,False{},is_primitive_origin(o),True{},
      Equal.sym(Bool,is_primitive_origin(o),False{},hf),
      Equal.cong(Syntax.Origin,Bool,is_primitive_origin,o,Syntax.Primitive{Syntax.IntDomain{}},hp))))

def contains_fiber_mem(-n: Nat, -U: Data, -s: Structural.Configuration<n,U>, -d: Index.At(n), -p: U,
    +w: Structural.ContainsFiber<n,U,s,d,p>) ->
    Structural.InContains(n,U,s,d,p,Structural.contains_fiber_obj(n,U,s,d,p,w)):
  match w:
    case Structural.ContainsFiber{obj,mem}: mem

# Point BatchedIso helpers for optional 0..1 multiplicity on d_item.
def unit_iso_rel(-A: Data, -B: Data, x: A, y: B) -> Data:
  Unit

def unit_iso(-A: Data, -B: Data) -> Iso.Code<A,B>:
  Iso.Code{unit_iso_rel(A,B)}

def empty_forth_vec(-H: Data, absurd_h: @+x: H -> Empty, +len: Nat, +xs: Finite.Vec(H,len)) ->
    Batch.ForwardAt(Unit,Unit,H,Index.At(0n),Embedding.point(H),Embedding.point(Index.At(0n)),
      unit_iso(H,Index.At(0n)),len,xs):
  match len:
    case 0n: (Unit{},Unit{})
    case 1n+p:
      match xs:
        case Finite.Cell{x,xt}:
          Index.absurd(Batch.ForwardAt(Unit,Unit,H,Index.At(0n),Embedding.point(H),Embedding.point(Index.At(0n)),
            unit_iso(H,Index.At(0n)),1n+p,Finite.Cell{x,xt}),absurd_h(x))

def empty_back_vec(-H: Data, +len: Nat, +ys: Finite.Vec(Index.At(0n),len)) ->
    Batch.BackwardAt(Unit,Unit,H,Index.At(0n),Embedding.point(H),Embedding.point(Index.At(0n)),
      unit_iso(H,Index.At(0n)),len,ys):
  match len:
    case 0n: (Unit{},Unit{})
    case 1n+p:
      match ys:
        case Finite.Cell{y,yt}:
          Index.absurd(Batch.BackwardAt(Unit,Unit,H,Index.At(0n),Embedding.point(H),Embedding.point(Index.At(0n)),
            unit_iso(H,Index.At(0n)),1n+p,Finite.Cell{y,yt}),y)

def empty_point_iso(-H: Data, -I: Data, +fi: Fn.Code<H,I>, absurd_h: @+x: H -> Empty) ->
    BatchedIso.Iso<Unit,Unit,H,Index.At(0n),I,Index.At(0n),
      Embedding.point(H),Embedding.point(Index.At(0n)),fi,Fn.identity(Index.At(0n))>:
  BatchedIso.Iso{
    unit_iso(H,Index.At(0n)),
    len => xs => empty_forth_vec(H,absurd_h,len,xs),
    len => ys => empty_back_vec(H,len,ys),
    x1 => x2 => y1 => y2 => same => r1 => r2 => Index.absurd({y1 == y2 : Index.At(0n)},y1),
    x1 => x2 => y1 => y2 => same => r1 => r2 => Index.absurd(Key.Same(H,I,fi,x1,x2),y1)
  }

def empty_in_range(-H: Data, -I: Data, +fi: Fn.Code<H,I>, +r: Builtin.Range,
    absurd_h1: @+x: H -> Empty, absurd_h2: @+x: H -> Empty,
    c: AbstractMultiplicity.CountInRange(r,0n)) ->
    Range.InRange(H,I,fi,r):
  Range.iso_backward(Unit,Unit,H,Index.At(0n),I,Index.At(0n),
    Embedding.point(H),Embedding.point(Index.At(0n)),fi,Fn.identity(Index.At(0n)),r,
    empty_point_iso(H,I,fi,absurd_h1),
    empty_point_iso(H,I,fi,absurd_h2),
    AbstractMultiplicity.fin_in_range_of(r,0n,c))

def idx1_unique(+y1: Index.At(1n), +y2: Index.At(1n)) -> {y1 == y2 : Index.At(1n)}:
  match y1:
    case Index.ZeroIndex{}:
      match y2:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{emp2}: Index.absurd({Index.ZeroIndex{} == Index.NextIndex{emp2} : Index.At(1n)},emp2)
    case Index.NextIndex{emp1}: Index.absurd({Index.NextIndex{emp1} == y2 : Index.At(1n)},emp1)

def const_idx1_vec(+len: Nat) -> Finite.Vec(Index.At(1n),len):
  match len:
    case 0n: Unit{}
    case 1n+p: Finite.Cell{Index.ZeroIndex{},const_idx1_vec(p)}

def const_h_vec(-H: Data, +h0: H, +len: Nat) -> Finite.Vec(H,len):
  match len:
    case 0n: Unit{}
    case 1n+p: Finite.Cell{h0,const_h_vec(H,h0,p)}

def singleton_forth_rels(-H: Data, +len: Nat, +xs: Finite.Vec(H,len)) ->
    Batch.Related(Unit,Unit,H,Index.At(1n),Embedding.point(H),Embedding.point(Index.At(1n)),
      unit_iso(H,Index.At(1n)),len,xs,const_idx1_vec(len)):
  match len:
    case 0n: Unit{}
    case 1n+p:
      match xs:
        case Finite.Cell{x,xt}:
          Finite.Cell{Iso.Rel{Iso.Witness{Unit{}},Ends.Ends{{==},{==}}},singleton_forth_rels(H,p,xt)}

def singleton_back_rels(-H: Data, +h0: H, +len: Nat, +ys: Finite.Vec(Index.At(1n),len)) ->
    Batch.Related(Unit,Unit,H,Index.At(1n),Embedding.point(H),Embedding.point(Index.At(1n)),
      unit_iso(H,Index.At(1n)),len,const_h_vec(H,h0,len),ys):
  match len:
    case 0n: Unit{}
    case 1n+p:
      match ys:
        case Finite.Cell{y,yt}:
          Finite.Cell{Iso.Rel{Iso.Witness{Unit{}},Ends.Ends{{==},{==}}},singleton_back_rels(H,h0,p,yt)}

def singleton_point_iso(-H: Data, -I: Data, +fi: Fn.Code<H,I>, +h0: H, +i0: I,
    all_i0_1: @+x: H -> Fn.At(H,I,fi,x,i0),
    all_i0_2: @+x: H -> Fn.At(H,I,fi,x,i0)) ->
    BatchedIso.Iso<Unit,Unit,H,Index.At(1n),I,Index.At(1n),
      Embedding.point(H),Embedding.point(Index.At(1n)),fi,Fn.identity(Index.At(1n))>:
  match fi:
    case Fn.Code{kf}:
      BatchedIso.Iso{
        unit_iso(H,Index.At(1n)),
        len => xs => (const_idx1_vec(len),singleton_forth_rels(H,len,xs)),
        len => ys => (const_h_vec(H,h0,len),singleton_back_rels(H,h0,len,ys)),
        x1 => x2 => y1 => y2 => same => r1 => r2 => idx1_unique(y1,y2),
        x1 => x2 => y1 => y2 => same => r1 => r2 =>
          Equal.trans(I,kf(x1),i0,kf(x2),
            Equal.sym(I,i0,kf(x1),all_i0_1(x1)),
            all_i0_2(x2))
      }

def singleton_in_range(-H: Data, -I: Data, +fi: Fn.Code<H,I>, +r: Builtin.Range,
    +h0: H, +i0: I,
    all_i0_1: @+x: H -> Fn.At(H,I,fi,x,i0),
    all_i0_2: @+x: H -> Fn.At(H,I,fi,x,i0),
    all_i0_3: @+x: H -> Fn.At(H,I,fi,x,i0),
    all_i0_4: @+x: H -> Fn.At(H,I,fi,x,i0),
    c: AbstractMultiplicity.CountInRange(r,1n)) ->
    Range.InRange(H,I,fi,r):
  Range.iso_backward(Unit,Unit,H,Index.At(1n),I,Index.At(1n),
    Embedding.point(H),Embedding.point(Index.At(1n)),fi,Fn.identity(Index.At(1n)),r,
    singleton_point_iso(H,I,fi,h0,i0,all_i0_1,all_i0_2),
    singleton_point_iso(H,I,fi,h0,i0,all_i0_3,all_i0_4),
    AbstractMultiplicity.fin_in_range_of(r,1n,c))

def unique_singleton_rel(-U: Data, +p0: U, +x0: U, +x: U,
    ex: {x0 == x : U}) ->
    (&p: U ->
      (Structural.Member<Pair.LinkPair<U,U>,Candidate.singleton_vcode(Pair.LinkPair<U,U>,Pair.LinkPair{p0,x0}),Pair.LinkPair{p,x}> &
       (@+p1: U -> @+p2: U ->
        Structural.Member<Pair.LinkPair<U,U>,Candidate.singleton_vcode(Pair.LinkPair<U,U>,Pair.LinkPair{p0,x0}),Pair.LinkPair{p1,x}> ->
        Structural.Member<Pair.LinkPair<U,U>,Candidate.singleton_vcode(Pair.LinkPair<U,U>,Pair.LinkPair{p0,x0}),Pair.LinkPair{p2,x}> ->
        {p1 == p2 : U}))):
  (p0,
   ((%ex : Structural.Member<Pair.LinkPair<U,U>,Candidate.singleton_vcode(Pair.LinkPair<U,U>,Pair.LinkPair{p0,x0}),Pair.LinkPair{p0,_}>
     singleton_member(Pair.LinkPair<U,U>,Pair.LinkPair{p0,x0})),
    p1 => p2 => m1 => m2 =>
      Equal.trans(U,p1,p0,p2,
        Equal.sym(U,p0,p1,pair_eq_left(U,U,p0,x0,p1,x,
          singleton_member_eq(Pair.LinkPair<U,U>,Pair.LinkPair{p0,x0},Pair.LinkPair{p1,x},m1))),
        pair_eq_left(U,U,p0,x0,p2,x,
          singleton_member_eq(Pair.LinkPair<U,U>,Pair.LinkPair{p0,x0},Pair.LinkPair{p2,x},m2)))))

# ============================================================================
# Section 2: Parametric Structural Satisfaction & Admissibility for ALL +b: Bool
# ============================================================================

def item_head_valid(+b: Bool) -> Vertex.Valid(Candidate.U_of(b),Candidate.item_head(b)):
  match b:
    case True{}: singleton_vertex_valid(Candidate.U_true(),Candidate.o1_true())
    case False{}: empty_vertex_valid(Candidate.U_false())

def config_admitted_at(+b: Bool, +d: Index.At(4n)) ->
    Vertex.Valid(Candidate.U_of(b),Structural.head_at(4n,Candidate.U_of(b),Candidate.config(b),d)):
  match d:
    case Index.ZeroIndex{}: singleton_vertex_valid(Candidate.U_of(b),Candidate.o0_of(b))
    case Index.NextIndex{Index.ZeroIndex{}}: int_domain_vertex_valid(b)
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}: item_head_valid(b)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}: item_head_valid(b)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}:
      Index.absurd(Vertex.Valid(Candidate.U_of(b),Structural.head_at(4n,Candidate.U_of(b),Candidate.config(b),
        Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}})),emp)

def config_admitted(+b: Bool) -> Structural.Admitted(4n,Candidate.U_of(b),Candidate.config(b)):
  d => config_admitted_at(b,d)

def config_admitted_copies(+k: Nat, +b: Bool) ->
    Structural.Copies(k,Structural.Admitted(4n,Candidate.U_of(b),Candidate.config(b))):
  match k:
    case 0n: Unit{}
    case 1n+p: (config_admitted(b),config_admitted_copies(p,b))

def config_admitted_inv_copies(+k: Nat, +b: Bool) ->
    Invariance.Copies(Structural.Admitted(4n,Candidate.U_of(b),Candidate.config(b)),k):
  match k:
    case 0n: Unit{}
    case 1n+p: (config_admitted(b),config_admitted_inv_copies(p,b))

def config_model_admitted_oracle(+b: Bool) ->
    Adm.ModelAdmittedOracle(Source.ast(),Source.d_sing(),Candidate.U_of(b),
      StructBridge.interpret_ast_code(Source.ast(),Source.d_sing(),Candidate.U_of(b),Candidate.config(b))):
  Adm.interpret_ast_admitted_oracle(Source.ast(),Source.d_sing(),Candidate.U_of(b),Candidate.config(b),
    k => config_admitted_inv_copies(k,b))

def cast_in_head(+b: Bool, +d: Index.At(4n), -u1: Candidate.U_of(b), -u2: Candidate.U_of(b),
    eq: {u1 == u2 : Candidate.U_of(b)},
    mem: Structural.InHead(4n,Candidate.U_of(b),Candidate.config(b),d,u1)) ->
    Structural.InHead(4n,Candidate.U_of(b),Candidate.config(b),d,u2):
  %eq : Structural.InHead(4n,Candidate.U_of(b),Candidate.config(b),d,_)
  mem

def int_contains_typed_box(+b: Bool, +p: Candidate.U_of(b), +x: Candidate.U_of(b),
    +bx: Vertex.Box<Z.Integer>,
    +owned: {Candidate.int_contains_emb(b,Vertex.unbox(Z.Integer,bx)) == Pair.LinkPair{p,x} :
      Pair.LinkPair<Candidate.U_of(b),Candidate.U_of(b)>}) ->
    (Structural.InHead(4n,Candidate.U_of(b),Candidate.config(b),Source.d_int(),x) &
     (&c: Index.At(4n) ->
       ({EffCore.row_parent(4n,Source.core(),Source.d_int()) == Some{c} : Maybe<&2,Index.At(4n)>} &
        Structural.InHead(4n,Candidate.U_of(b),Candidate.config(b),c,p)))):
  match bx:
    case Vertex.Box{n}:
      +ep: {Candidate.o0_of(b) == p : Candidate.U_of(b)} =
        pair_eq_left(Candidate.U_of(b),Candidate.U_of(b),Candidate.o0_of(b),Inr{n},p,x,owned)
      +ex: {Inr{n} == x : Candidate.U_of(b)} =
        pair_eq_right(Candidate.U_of(b),Candidate.U_of(b),Candidate.o0_of(b),Inr{n},p,x,owned)
      (Structural.Member{Vertex.Box{n},ex},
       (Source.d_sing(),({==},
         cast_in_head(b,Source.d_sing(),Candidate.o0_of(b),p,ep,
           singleton_member(Candidate.U_of(b),Candidate.o0_of(b))))))

def config_contains_typed_item(+b: Bool, +p: Candidate.U_of(b), +x: Candidate.U_of(b),
    mem: Structural.InContains(4n,Candidate.U_of(b),Candidate.config(b),Source.d_item(),p,x)) ->
    (Structural.InHead(4n,Candidate.U_of(b),Candidate.config(b),Source.d_item(),x) &
     (&c: Index.At(4n) ->
       ({EffCore.row_parent(4n,Source.core(),Source.d_item()) == Some{c} : Maybe<&2,Index.At(4n)>} &
        Structural.InHead(4n,Candidate.U_of(b),Candidate.config(b),c,p)))):
  match b:
    case False{}:
      empty_member_absurd(Pair.LinkPair<Candidate.U_false(),Candidate.U_false()>,
        Structural.InHead(4n,Candidate.U_false(),Candidate.config(False{}),Source.d_item(),x) &
        (&c: Index.At(4n) ->
          ({EffCore.row_parent(4n,Source.core(),Source.d_item()) == Some{c} : Maybe<&2,Index.At(4n)>} &
           Structural.InHead(4n,Candidate.U_false(),Candidate.config(False{}),c,p))),
        Pair.LinkPair{p,x},mem)
    case True{}:
      with_pair_type(
        {Candidate.o0_true() == p : Candidate.U_true()},
        {Candidate.o1_true() == x : Candidate.U_true()},
        Structural.InHead(4n,Candidate.U_true(),Candidate.config(True{}),Source.d_item(),x) &
        (&c: Index.At(4n) ->
          ({EffCore.row_parent(4n,Source.core(),Source.d_item()) == Some{c} : Maybe<&2,Index.At(4n)>} &
           Structural.InHead(4n,Candidate.U_true(),Candidate.config(True{}),c,p))),
        singleton_pair_member_eqs(Candidate.U_true(),Candidate.U_true(),
          Candidate.o0_true(),Candidate.o1_true(),p,x,mem),
        ep => ex =>
          (cast_in_head(True{},Source.d_item(),Candidate.o1_true(),x,ex,
             singleton_member(Candidate.U_true(),Candidate.o1_true())),
           (Source.d_sing(),({==},
             cast_in_head(True{},Source.d_sing(),Candidate.o0_true(),p,ep,
               singleton_member(Candidate.U_true(),Candidate.o0_true()))))))

def config_contains_typed_at(+b: Bool, +d: Index.At(4n), +p: Candidate.U_of(b), +x: Candidate.U_of(b),
    mem: Structural.InContains(4n,Candidate.U_of(b),Candidate.config(b),d,p,x)) ->
    (Structural.InHead(4n,Candidate.U_of(b),Candidate.config(b),d,x) &
     (&c: Index.At(4n) ->
       ({EffCore.row_parent(4n,Source.core(),d) == Some{c} : Maybe<&2,Index.At(4n)>} &
        Structural.InHead(4n,Candidate.U_of(b),Candidate.config(b),c,p)))):
  match d:
    case Index.ZeroIndex{}:
      empty_member_absurd(Pair.LinkPair<Candidate.U_of(b),Candidate.U_of(b)>,
        Structural.InHead(4n,Candidate.U_of(b),Candidate.config(b),Source.d_sing(),x) &
        (&c: Index.At(4n) ->
          ({EffCore.row_parent(4n,Source.core(),Source.d_sing()) == Some{c} : Maybe<&2,Index.At(4n)>} &
           Structural.InHead(4n,Candidate.U_of(b),Candidate.config(b),c,p))),
        Pair.LinkPair{p,x},mem)
    case Index.NextIndex{Index.ZeroIndex{}}:
      with_member_poly(Pair.LinkPair<Candidate.U_of(b),Candidate.U_of(b)>,
        Candidate.int_contains_of(b),Pair.LinkPair{p,x},
        Structural.InHead(4n,Candidate.U_of(b),Candidate.config(b),Source.d_int(),x) &
        (&c: Index.At(4n) ->
          ({EffCore.row_parent(4n,Source.core(),Source.d_int()) == Some{c} : Maybe<&2,Index.At(4n)>} &
           Structural.InHead(4n,Candidate.U_of(b),Candidate.config(b),c,p))),
        mem,
        bx => owned => int_contains_typed_box(b,p,x,bx,owned))
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      config_contains_typed_item(b,p,x,mem)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      empty_member_absurd(Pair.LinkPair<Candidate.U_of(b),Candidate.U_of(b)>,
        Structural.InHead(4n,Candidate.U_of(b),Candidate.config(b),Source.d_base(),x) &
        (&c: Index.At(4n) ->
          ({EffCore.row_parent(4n,Source.core(),Source.d_base()) == Some{c} : Maybe<&2,Index.At(4n)>} &
           Structural.InHead(4n,Candidate.U_of(b),Candidate.config(b),c,p))),
        Pair.LinkPair{p,x},mem)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}:
      Index.absurd(
        Structural.InHead(4n,Candidate.U_of(b),Candidate.config(b),
          Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}},x) &
        (&c: Index.At(4n) ->
          ({EffCore.row_parent(4n,Source.core(),
             Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}) == Some{c} : Maybe<&2,Index.At(4n)>} &
           Structural.InHead(4n,Candidate.U_of(b),Candidate.config(b),c,p))),emp)

def config_deref_typed_at(+b: Bool, +d: Index.At(4n), +x: Candidate.U_of(b), +t: Candidate.U_of(b),
    mem: Structural.InDeref(4n,Candidate.U_of(b),Candidate.config(b),d,x,t)) ->
    (Structural.InHead(4n,Candidate.U_of(b),Candidate.config(b),d,x) &
     (&c: Index.At(4n) ->
       ({EffCore.row_target(4n,Source.core(),d) == Some{c} : Maybe<&2,Index.At(4n)>} &
        Structural.InHead(4n,Candidate.U_of(b),Candidate.config(b),c,t)))):
  match d:
    case Index.ZeroIndex{}:
      empty_member_absurd(Pair.LinkPair<Candidate.U_of(b),Candidate.U_of(b)>,
        Structural.InHead(4n,Candidate.U_of(b),Candidate.config(b),Source.d_sing(),x) &
        (&c: Index.At(4n) -> ({EffCore.row_target(4n,Source.core(),Source.d_sing()) == Some{c} : Maybe<&2,Index.At(4n)>} &
          Structural.InHead(4n,Candidate.U_of(b),Candidate.config(b),c,t))),Pair.LinkPair{x,t},mem)
    case Index.NextIndex{Index.ZeroIndex{}}:
      empty_member_absurd(Pair.LinkPair<Candidate.U_of(b),Candidate.U_of(b)>,
        Structural.InHead(4n,Candidate.U_of(b),Candidate.config(b),Source.d_int(),x) &
        (&c: Index.At(4n) -> ({EffCore.row_target(4n,Source.core(),Source.d_int()) == Some{c} : Maybe<&2,Index.At(4n)>} &
          Structural.InHead(4n,Candidate.U_of(b),Candidate.config(b),c,t))),Pair.LinkPair{x,t},mem)
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      empty_member_absurd(Pair.LinkPair<Candidate.U_of(b),Candidate.U_of(b)>,
        Structural.InHead(4n,Candidate.U_of(b),Candidate.config(b),Source.d_item(),x) &
        (&c: Index.At(4n) -> ({EffCore.row_target(4n,Source.core(),Source.d_item()) == Some{c} : Maybe<&2,Index.At(4n)>} &
          Structural.InHead(4n,Candidate.U_of(b),Candidate.config(b),c,t))),Pair.LinkPair{x,t},mem)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      empty_member_absurd(Pair.LinkPair<Candidate.U_of(b),Candidate.U_of(b)>,
        Structural.InHead(4n,Candidate.U_of(b),Candidate.config(b),Source.d_base(),x) &
        (&c: Index.At(4n) -> ({EffCore.row_target(4n,Source.core(),Source.d_base()) == Some{c} : Maybe<&2,Index.At(4n)>} &
          Structural.InHead(4n,Candidate.U_of(b),Candidate.config(b),c,t))),Pair.LinkPair{x,t},mem)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}:
      Index.absurd(
        Structural.InHead(4n,Candidate.U_of(b),Candidate.config(b),
          Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}},x) &
        (&c: Index.At(4n) -> ({EffCore.row_target(4n,Source.core(),
          Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}) == Some{c} : Maybe<&2,Index.At(4n)>} &
          Structural.InHead(4n,Candidate.U_of(b),Candidate.config(b),c,t))),emp)

def config_typed(+b: Bool) -> Structural.Typed(4n,Candidate.U_of(b),Source.core(),Candidate.config(b)):
  (d => p => x => mem => config_contains_typed_at(b,d,p,x,mem),
   d => x => t => mem => config_deref_typed_at(b,d,x,t,mem))

def config_typed_copies(+k: Nat, +b: Bool) ->
    Structural.Copies(k,Structural.Typed(4n,Candidate.U_of(b),Source.core(),Candidate.config(b))):
  match k:
    case 0n: Unit{}
    case 1n+p: (config_typed(b),config_typed_copies(p,b))

def config_cfib_in_head(+b: Bool, +d: Index.At(4n), +pu: Candidate.U_of(b),
    +y: Structural.ContainsFiber<4n,Candidate.U_of(b),Candidate.config(b),d,pu>) ->
    Structural.InHead(4n,Candidate.U_of(b),Candidate.config(b),d,
      Structural.contains_fiber_obj(4n,Candidate.U_of(b),Candidate.config(b),d,pu,y)):
  +xu: Candidate.U_of(b) = Structural.contains_fiber_obj(4n,Candidate.U_of(b),Candidate.config(b),d,pu,y)
  with_pair_type(
    Structural.InHead(4n,Candidate.U_of(b),Candidate.config(b),d,xu),
    &c: Index.At(4n) -> ({EffCore.row_parent(4n,Source.core(),d) == Some{c} : Maybe<&2,Index.At(4n)>} &
      Structural.InHead(4n,Candidate.U_of(b),Candidate.config(b),c,pu)),
    Structural.InHead(4n,Candidate.U_of(b),Candidate.config(b),d,xu),
    config_contains_typed_at(b,d,pu,xu,contains_fiber_mem(4n,Candidate.U_of(b),Candidate.config(b),d,pu,y)),
    hx => par => hx)

def config_contains_heads_vec(+b: Bool, +d: Index.At(4n), +pu: Candidate.U_of(b), +len: Nat,
    +ys: Finite.Vec(Structural.ContainsFiber<4n,Candidate.U_of(b),Candidate.config(b),d,pu>,len)) ->
    Interpret.ContainsHeadsVec(4n,Candidate.U_of(b),Candidate.config(b),d,pu,len,ys):
  match len:
    case 0n: Unit{}
    case 1n+p:
      match ys:
        case Finite.Cell{y,yt}:
          Finite.Cell{config_cfib_in_head(b,d,pu,y),config_contains_heads_vec(b,d,pu,p,yt)}

def config_batch_contains_heads(+b: Bool) ->
    Interpret.BatchContainsHeads(4n,Candidate.U_of(b),Candidate.config(b)):
  d => pu => len => ys => config_contains_heads_vec(b,d,pu,len,ys)

def config_batch_deref_targets_at(+b: Bool, +d: Index.At(4n), +t: Index.At(4n),
    htgt: {EffCore.row_target(4n,Source.core(),d) == Some{t} : Maybe<&2,Index.At(4n)>},
    +len: Nat, +xs: Finite.Vec(Candidate.U_of(b),len),
    hxs: Interpret.HeadMembersVec(4n,Candidate.U_of(b),Candidate.config(b),d,len,xs)) ->
    Interpret.DerefStepsVec(4n,Candidate.U_of(b),Source.core(),Candidate.config(b),d,len,xs):
  match d:
    case Index.ZeroIndex{}:
      Source.none_some_absurd(Index.At(4n),Interpret.DerefStepsVec(4n,Candidate.U_of(b),Source.core(),Candidate.config(b),Source.d_sing(),len,xs),t,htgt)
    case Index.NextIndex{Index.ZeroIndex{}}:
      Source.none_some_absurd(Index.At(4n),Interpret.DerefStepsVec(4n,Candidate.U_of(b),Source.core(),Candidate.config(b),Source.d_int(),len,xs),t,htgt)
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      Source.none_some_absurd(Index.At(4n),Interpret.DerefStepsVec(4n,Candidate.U_of(b),Source.core(),Candidate.config(b),Source.d_item(),len,xs),t,htgt)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      Source.none_some_absurd(Index.At(4n),Interpret.DerefStepsVec(4n,Candidate.U_of(b),Source.core(),Candidate.config(b),Source.d_base(),len,xs),t,htgt)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}:
      Index.absurd(Interpret.DerefStepsVec(4n,Candidate.U_of(b),Source.core(),Candidate.config(b),
        Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}},len,xs),emp)

def config_batch_deref_targets(+b: Bool) ->
    Interpret.BatchDerefTargets(4n,Candidate.U_of(b),Source.core(),Candidate.config(b)):
  d => t => htgt => len => xs => hxs => config_batch_deref_targets_at(b,d,t,htgt,len,xs,hxs)

def config_bct_one(+b: Bool, +d: Index.At(4n), +x: Candidate.U_of(b),
    +w: GroupSupport.ChildObjectsFiber<4n,Candidate.U_of(b),
      CompileFamily.family_code(Source.ast(),Source.d_sing()),Candidate.config(b),d,x>) ->
    Pair.LinkPair<
      Structural.InHead(4n,Candidate.U_of(b),Candidate.config(b),
        GroupSemantics.child_witness_anc(4n,Candidate.U_of(b),
          CompileFamily.family_code(Source.ast(),Source.d_sing()),Candidate.config(b),d,x,w),x),
      Structural.InHead(4n,Candidate.U_of(b),Candidate.config(b),
        GroupSemantics.child_witness_decl(4n,Candidate.U_of(b),
          CompileFamily.family_code(Source.ast(),Source.d_sing()),Candidate.config(b),d,x,w),
        GroupSupport.child_objects_obj(4n,Candidate.U_of(b),
          CompileFamily.family_code(Source.ast(),Source.d_sing()),Candidate.config(b),d,x,w))>:
  match w:
    case GroupSupport.ChildObjectWitness{a,ha,c,pe,y0,hcont}:
      +a: Index.At(4n) = a
      +c: Index.At(4n) = c
      +y0: Candidate.U_of(b) = y0
      GroupSemantics.child_fiber_heads_of_typed_res(4n,Candidate.U_of(b),Source.core(),Candidate.config(b),a,c,
        GroupSemantics.ast_parent_to_core(Source.ast(),Source.d_sing(),c,a,pe),x,y0,
        config_contains_typed_at(b,c,x,y0,hcont))

def config_bct_vec(+b: Bool, +d: Index.At(4n), +x: Candidate.U_of(b), +len: Nat,
    +ws: Finite.Vec(GroupSupport.ChildObjectsFiber<4n,Candidate.U_of(b),
      CompileFamily.family_code(Source.ast(),Source.d_sing()),Candidate.config(b),d,x>,len)) ->
    GroupSemantics.ChildTypedVec(4n,Candidate.U_of(b),
      CompileFamily.family_code(Source.ast(),Source.d_sing()),Candidate.config(b),d,x,len,ws):
  match len:
    case 0n: Unit{}
    case 1n+q:
      match ws:
        case Finite.Cell{w,wt}:
          Finite.Cell{config_bct_one(b,d,x,w),config_bct_vec(b,d,x,q,wt)}

def config_bct(+b: Bool, +d: Index.At(4n)) ->
    GroupSemantics.BatchChildTyped(4n,Candidate.U_of(b),
      CompileFamily.family_code(Source.ast(),Source.d_sing()),Candidate.config(b),d):
  x => len => ws => config_bct_vec(b,d,x,len,ws)

# Rooted for ALL +b: Bool.
def int_head_not_o0_box(+b: Bool, +bx: Vertex.Box<Z.Integer>,
    owned: {Candidate.encode_int_of(b,Vertex.unbox(Z.Integer,bx)) == Candidate.o0_of(b) : Candidate.U_of(b)}) -> Empty:
  match bx:
    case Vertex.Box{n}:
      Candidate.int_neq_atom_of(b,n,Index.ZeroIndex{},owned)

def int_head_not_o0(+b: Bool,
    mem: Structural.InHead(4n,Candidate.U_of(b),Candidate.config(b),Source.d_int(),Candidate.o0_of(b))) -> Empty:
  with_member_poly(Candidate.U_of(b),R.domain(Candidate.U_of(b),Candidate.integers_of(b)),
    Candidate.o0_of(b),Empty,mem,
    bx => owned => int_head_not_o0_box(b,bx,owned))

def item_head_not_o0(+b: Bool,
    mem: Structural.Member<Candidate.U_of(b),Candidate.item_head(b),Candidate.o0_of(b)>) -> Empty:
  match b:
    case False{}: empty_member_absurd(Candidate.U_false(),Empty,Candidate.o0_false(),mem)
    case True{}:
      Candidate.o1_neq_o0_true(singleton_member_eq(Candidate.U_true(),Candidate.o1_true(),Candidate.o0_true(),mem))

def config_root_not_in_nonroot(+b: Bool, +d: Index.At(4n),
    hne: {d == Source.d_sing() : Index.At(4n)} -> Empty,
    mem: Structural.InHead(4n,Candidate.U_of(b),Candidate.config(b),d,Candidate.o0_of(b))) -> Empty:
  match d:
    case Index.ZeroIndex{}: hne({==})
    case Index.NextIndex{Index.ZeroIndex{}}: int_head_not_o0(b,mem)
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}: item_head_not_o0(b,mem)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}: item_head_not_o0(b,mem)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}: emp

def config_root_cover_atom(+b: Bool, +a: Index.At(1n+Candidate.AtomRest(b))) ->
    Either<&1,&1,{Inl{a} == Candidate.o0_of(b) : Candidate.U_of(b)},
      &d: Index.At(4n) -> (({d == Source.d_sing() : Index.At(4n)} -> Empty) &
        Structural.InHead(4n,Candidate.U_of(b),Candidate.config(b),d,Inl{a}))>:
  match b:
    case False{}:
      match a:
        case Index.ZeroIndex{}: Inl{{==}}
        case Index.NextIndex{emp}:
          Index.absurd(
            Either<&1,&1,{Inl{Index.NextIndex{emp}} == Candidate.o0_false() : Candidate.U_false()},
              &d: Index.At(4n) -> (({d == Source.d_sing() : Index.At(4n)} -> Empty) &
                Structural.InHead(4n,Candidate.U_false(),Candidate.config(False{}),d,Inl{Index.NextIndex{emp}}))>,emp)
    case True{}:
      match a:
        case Index.ZeroIndex{}: Inl{{==}}
        case Index.NextIndex{Index.ZeroIndex{}}:
          Inr{(Source.d_item(),
               (eq => idx_eq_absurd(4n,Source.d_item(),Source.d_sing(),{==},eq),
                singleton_member(Candidate.U_true(),Candidate.o1_true())))}
        case Index.NextIndex{Index.NextIndex{emp}}:
          Index.absurd(
            Either<&1,&1,{Inl{Index.NextIndex{Index.NextIndex{emp}}} == Candidate.o0_true() : Candidate.U_true()},
              &d: Index.At(4n) -> (({d == Source.d_sing() : Index.At(4n)} -> Empty) &
                Structural.InHead(4n,Candidate.U_true(),Candidate.config(True{}),d,Inl{Index.NextIndex{Index.NextIndex{emp}}}))>,emp)

def config_root_cover(+b: Bool, +x: Candidate.U_of(b)) ->
    Either<&1,&1,{x == Candidate.o0_of(b) : Candidate.U_of(b)},
      &d: Index.At(4n) -> (({d == Source.d_sing() : Index.At(4n)} -> Empty) &
        Structural.InHead(4n,Candidate.U_of(b),Candidate.config(b),d,x))>:
  match x:
    case Inl{a}: config_root_cover_atom(b,a)
    case Inr{n}:
      Inr{(Source.d_int(),
           (eq => idx_eq_absurd(4n,Source.d_int(),Source.d_sing(),{==},eq),
            Structural.Member{Vertex.Box{n},{==}}))}

def config_rooted(+b: Bool) -> Structural.Rooted(4n,Candidate.U_of(b),Source.core(),Candidate.config(b)):
  ((singleton_member(Candidate.U_of(b),Candidate.o0_of(b)),
    x => hx => Equal.sym(Candidate.U_of(b),Candidate.o0_of(b),x,
      singleton_member_eq(Candidate.U_of(b),Candidate.o0_of(b),x,hx))),
   (d => hne => mem => config_root_not_in_nonroot(b,d,hne,mem),
    x => config_root_cover(b,x)))

# LocalConditions for ALL +b: Bool.
def config_inherits_at(+b: Bool, +d: Index.At(4n), +c: Index.At(4n),
    hsup: {EffCore.row_super(4n,Source.core(),d) == Some{c} : Maybe<&2,Index.At(4n)>},
    +x: Candidate.U_of(b), hx: Structural.InHead(4n,Candidate.U_of(b),Candidate.config(b),d,x)) ->
    Structural.InHead(4n,Candidate.U_of(b),Candidate.config(b),c,x):
  match d:
    case Index.ZeroIndex{}:
      Source.none_some_absurd(Index.At(4n),Structural.InHead(4n,Candidate.U_of(b),Candidate.config(b),c,x),c,hsup)
    case Index.NextIndex{Index.ZeroIndex{}}:
      Source.none_some_absurd(Index.At(4n),Structural.InHead(4n,Candidate.U_of(b),Candidate.config(b),c,x),c,hsup)
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      %Views.some_idx_inj(4n,Source.d_base(),c,hsup) :
        Structural.InHead(4n,Candidate.U_of(b),Candidate.config(b),_,x)
      hx
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      Source.none_some_absurd(Index.At(4n),Structural.InHead(4n,Candidate.U_of(b),Candidate.config(b),c,x),c,hsup)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}:
      Index.absurd(Structural.InHead(4n,Candidate.U_of(b),Candidate.config(b),c,x),emp)

def config_inherits(+b: Bool) -> Structural.Inherits(4n,Candidate.U_of(b),Source.core(),Candidate.config(b)):
  d => c => hsup => x => hx => config_inherits_at(b,d,c,hsup,x,hx)

def int_contains_parent_eq_box(+b: Bool, +p: Candidate.U_of(b), +x: Candidate.U_of(b),
    +bx: Vertex.Box<Z.Integer>,
    owned: {Candidate.int_contains_emb(b,Vertex.unbox(Z.Integer,bx)) == Pair.LinkPair{p,x} :
      Pair.LinkPair<Candidate.U_of(b),Candidate.U_of(b)>}) ->
    {Candidate.o0_of(b) == p : Candidate.U_of(b)}:
  match bx:
    case Vertex.Box{n}:
      pair_eq_left(Candidate.U_of(b),Candidate.U_of(b),Candidate.o0_of(b),Inr{n},p,x,owned)

def int_contains_parent_eq(+b: Bool, +p: Candidate.U_of(b), +x: Candidate.U_of(b),
    mem: Structural.InContains(4n,Candidate.U_of(b),Candidate.config(b),Source.d_int(),p,x)) ->
    {Candidate.o0_of(b) == p : Candidate.U_of(b)}:
  with_member_poly(Pair.LinkPair<Candidate.U_of(b),Candidate.U_of(b)>,
    Candidate.int_contains_of(b),Pair.LinkPair{p,x},{Candidate.o0_of(b) == p : Candidate.U_of(b)},mem,
    bx => owned => int_contains_parent_eq_box(b,p,x,bx,owned))

def config_parents_int_box(+b: Bool, +x: Candidate.U_of(b), +bx: Vertex.Box<Z.Integer>,
    owned: {Candidate.encode_int_of(b,Vertex.unbox(Z.Integer,bx)) == x : Candidate.U_of(b)}) ->
    Structural.UniqueParent(4n,Candidate.U_of(b),Candidate.config(b),Source.d_int(),x):
  match bx:
    case Vertex.Box{n}:
      (Candidate.o0_of(b),
       (Structural.Member{Vertex.Box{n},
          Pair.ext(Candidate.U_of(b),Candidate.U_of(b),
            Candidate.o0_of(b),Candidate.o0_of(b),Inr{n},x,{==},owned)},
        p1 => p2 => m1 => m2 =>
          Equal.trans(Candidate.U_of(b),p1,Candidate.o0_of(b),p2,
            Equal.sym(Candidate.U_of(b),Candidate.o0_of(b),p1,int_contains_parent_eq(b,p1,x,m1)),
            int_contains_parent_eq(b,p2,x,m2))))

def config_parents_item(+b: Bool, +x: Candidate.U_of(b),
    hx: Structural.InHead(4n,Candidate.U_of(b),Candidate.config(b),Source.d_item(),x)) ->
    Structural.UniqueParent(4n,Candidate.U_of(b),Candidate.config(b),Source.d_item(),x):
  match b:
    case False{}:
      empty_member_absurd(Candidate.U_false(),
        Structural.UniqueParent(4n,Candidate.U_false(),Candidate.config(False{}),Source.d_item(),x),x,hx)
    case True{}:
      unique_singleton_rel(Candidate.U_true(),Candidate.o0_true(),Candidate.o1_true(),x,
        singleton_member_eq(Candidate.U_true(),Candidate.o1_true(),x,hx))

def config_parents_at(+b: Bool, +d: Index.At(4n), +c: Index.At(4n),
    hpar: {EffCore.row_parent(4n,Source.core(),d) == Some{c} : Maybe<&2,Index.At(4n)>},
    +x: Candidate.U_of(b), hx: Structural.InHead(4n,Candidate.U_of(b),Candidate.config(b),d,x)) ->
    Structural.UniqueParent(4n,Candidate.U_of(b),Candidate.config(b),d,x):
  match d:
    case Index.ZeroIndex{}:
      Source.none_some_absurd(Index.At(4n),Structural.UniqueParent(4n,Candidate.U_of(b),Candidate.config(b),Source.d_sing(),x),c,hpar)
    case Index.NextIndex{Index.ZeroIndex{}}:
      with_member_poly(Candidate.U_of(b),R.domain(Candidate.U_of(b),Candidate.integers_of(b)),x,
        Structural.UniqueParent(4n,Candidate.U_of(b),Candidate.config(b),Source.d_int(),x),hx,
        bx => owned => config_parents_int_box(b,x,bx,owned))
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      config_parents_item(b,x,hx)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      Source.none_some_absurd(Index.At(4n),Structural.UniqueParent(4n,Candidate.U_of(b),Candidate.config(b),Source.d_base(),x),c,hpar)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}:
      Index.absurd(Structural.UniqueParent(4n,Candidate.U_of(b),Candidate.config(b),
        Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}},x),emp)

def config_parents(+b: Bool) -> Structural.Parents(4n,Candidate.U_of(b),Source.core(),Candidate.config(b)):
  d => c => hpar => x => hx => config_parents_at(b,d,c,hpar,x,hx)

def config_references_at(+b: Bool, +d: Index.At(4n), +c: Index.At(4n),
    htgt: {EffCore.row_target(4n,Source.core(),d) == Some{c} : Maybe<&2,Index.At(4n)>},
    +x: Candidate.U_of(b), hx: Structural.InHead(4n,Candidate.U_of(b),Candidate.config(b),d,x)) ->
    Structural.UniqueDeref(4n,Candidate.U_of(b),Candidate.config(b),d,x):
  match d:
    case Index.ZeroIndex{}:
      Source.none_some_absurd(Index.At(4n),Structural.UniqueDeref(4n,Candidate.U_of(b),Candidate.config(b),Source.d_sing(),x),c,htgt)
    case Index.NextIndex{Index.ZeroIndex{}}:
      Source.none_some_absurd(Index.At(4n),Structural.UniqueDeref(4n,Candidate.U_of(b),Candidate.config(b),Source.d_int(),x),c,htgt)
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      Source.none_some_absurd(Index.At(4n),Structural.UniqueDeref(4n,Candidate.U_of(b),Candidate.config(b),Source.d_item(),x),c,htgt)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      Source.none_some_absurd(Index.At(4n),Structural.UniqueDeref(4n,Candidate.U_of(b),Candidate.config(b),Source.d_base(),x),c,htgt)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}:
      Index.absurd(Structural.UniqueDeref(4n,Candidate.U_of(b),Candidate.config(b),
        Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}},x),emp)

def config_references(+b: Bool) -> Structural.References(4n,Candidate.U_of(b),Source.core(),Candidate.config(b)):
  d => c => htgt => x => hx => config_references_at(b,d,c,htgt,x,hx)

def config_keys_at(+b: Bool, +d: Index.At(4n),
    hk: {FamilyRef.kind(Index.At(4n),EffCore.row_ref(4n,Source.core(),d)) == Syntax.ReferenceSet{} : Syntax.DeclKind},
    +x: Candidate.U_of(b), +y: Candidate.U_of(b),
    ant: Structural.KeyAntecedent(4n,Candidate.U_of(b),Candidate.config(b),d,x,y)) -> {x == y : Candidate.U_of(b)}:
  match d:
    case Index.ZeroIndex{}: basic_not_refset({x == y : Candidate.U_of(b)},hk)
    case Index.NextIndex{Index.ZeroIndex{}}: basic_not_refset({x == y : Candidate.U_of(b)},hk)
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}: basic_not_refset({x == y : Candidate.U_of(b)},hk)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}: basic_not_refset({x == y : Candidate.U_of(b)},hk)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}:
      Index.absurd({x == y : Candidate.U_of(b)},emp)

def config_keys(+b: Bool) -> Structural.Keys(4n,Candidate.U_of(b),Source.core(),Candidate.config(b)):
  d => hk => x => y => ant => config_keys_at(b,d,hk,x,y,ant)

def cfib_singleton_obj(+n: Nat, -U: Data, +s: Structural.Configuration<n,U>, +d: Index.At(n),
    +p0: U, +x0: U, +p: U,
    hc: {Structural.contains_at(n,U,s,d) == Candidate.singleton_vcode(Pair.LinkPair<U,U>,Pair.LinkPair{p0,x0}) : Vertex.Code<Pair.LinkPair<U,U>>},
    +w: Structural.ContainsFiber<n,U,s,d,p>) ->
    {x0 == Structural.contains_fiber_obj(n,U,s,d,p,w) : U}:
  pair_eq_right(U,U,p0,x0,p,Structural.contains_fiber_obj(n,U,s,d,p,w),
    singleton_member_eq(Pair.LinkPair<U,U>,Pair.LinkPair{p0,x0},Pair.LinkPair{p,Structural.contains_fiber_obj(n,U,s,d,p,w)},
      (%hc : Structural.Member<Pair.LinkPair<U,U>,_,Pair.LinkPair{p,Structural.contains_fiber_obj(n,U,s,d,p,w)}>
       contains_fiber_mem(n,U,s,d,p,w))))

def cfib_empty_absurd(+n: Nat, -U: Data, +s: Structural.Configuration<n,U>, +d: Index.At(n), +p: U,
    hc: {Structural.contains_at(n,U,s,d) == Candidate.empty_vcode(Pair.LinkPair<U,U>) : Vertex.Code<Pair.LinkPair<U,U>>},
    +w: Structural.ContainsFiber<n,U,s,d,p>) -> Empty:
  empty_member_absurd(Pair.LinkPair<U,U>,Empty,Pair.LinkPair{p,Structural.contains_fiber_obj(n,U,s,d,p,w)},
    (%hc : Structural.Member<Pair.LinkPair<U,U>,_,Pair.LinkPair{p,Structural.contains_fiber_obj(n,U,s,d,p,w)}>
     contains_fiber_mem(n,U,s,d,p,w)))

def config_mult_item(+b: Bool, +p: Candidate.U_of(b), ep: {Candidate.o0_of(b) == p : Candidate.U_of(b)}) ->
    Range.InRange(Structural.ContainsFiber<4n,Candidate.U_of(b),Candidate.config(b),Source.d_item(),p>,
      Candidate.U_of(b),Structural.contains_fiber_key(4n,Candidate.U_of(b),Candidate.config(b),Source.d_item(),p),
      Defaults.optional()):
  match b:
    case False{}:
      empty_in_range(
        Structural.ContainsFiber<4n,Candidate.U_false(),Candidate.config(False{}),Source.d_item(),p>,
        Candidate.U_false(),
        Structural.contains_fiber_key(4n,Candidate.U_false(),Candidate.config(False{}),Source.d_item(),p),
        Defaults.optional(),
        w => cfib_empty_absurd(4n,Candidate.U_false(),Candidate.config(False{}),Source.d_item(),p,{==},w),
        w => cfib_empty_absurd(4n,Candidate.U_false(),Candidate.config(False{}),Source.d_item(),p,{==},w),
        (Unit{},Unit{}))
    case True{}:
      singleton_in_range(
        Structural.ContainsFiber<4n,Candidate.U_true(),Candidate.config(True{}),Source.d_item(),p>,
        Candidate.U_true(),
        Structural.contains_fiber_key(4n,Candidate.U_true(),Candidate.config(True{}),Source.d_item(),p),
        Defaults.optional(),
        Structural.ContainsFiber{Candidate.o1_true(),
          (%ep : Structural.Member<Pair.LinkPair<Candidate.U_true(),Candidate.U_true()>,
                   Candidate.singleton_pair_vcode(Candidate.U_true(),Candidate.o0_true(),Candidate.o1_true()),
                   Pair.LinkPair{_,Candidate.o1_true()}>
           singleton_member(Pair.LinkPair<Candidate.U_true(),Candidate.U_true()>,
             Pair.LinkPair{Candidate.o0_true(),Candidate.o1_true()}))},
        Candidate.o1_true(),
        w => cfib_singleton_obj(4n,Candidate.U_true(),Candidate.config(True{}),Source.d_item(),
               Candidate.o0_true(),Candidate.o1_true(),p,{==},w),
        w => cfib_singleton_obj(4n,Candidate.U_true(),Candidate.config(True{}),Source.d_item(),
               Candidate.o0_true(),Candidate.o1_true(),p,{==},w),
        w => cfib_singleton_obj(4n,Candidate.U_true(),Candidate.config(True{}),Source.d_item(),
               Candidate.o0_true(),Candidate.o1_true(),p,{==},w),
        w => cfib_singleton_obj(4n,Candidate.U_true(),Candidate.config(True{}),Source.d_item(),
               Candidate.o0_true(),Candidate.o1_true(),p,{==},w),
        (Unit{},Unit{}))

def config_mult_at(+b: Bool, +d: Index.At(4n), +c: Index.At(4n),
    hpar: {EffCore.row_parent(4n,Source.core(),d) == Some{c} : Maybe<&2,Index.At(4n)>},
    +p: Candidate.U_of(b), hp: Structural.InHead(4n,Candidate.U_of(b),Candidate.config(b),c,p)) ->
    Range.InRange(Structural.ContainsFiber<4n,Candidate.U_of(b),Candidate.config(b),d,p>,
      Candidate.U_of(b),Structural.contains_fiber_key(4n,Candidate.U_of(b),Candidate.config(b),d,p),
      EffCore.row_mult(4n,Source.core(),d)):
  match d:
    case Index.ZeroIndex{}:
      Source.none_some_absurd(Index.At(4n),
        Range.InRange(Structural.ContainsFiber<4n,Candidate.U_of(b),Candidate.config(b),Source.d_sing(),p>,
          Candidate.U_of(b),Structural.contains_fiber_key(4n,Candidate.U_of(b),Candidate.config(b),Source.d_sing(),p),
          EffCore.row_mult(4n,Source.core(),Source.d_sing())),c,hpar)
    case Index.NextIndex{Index.ZeroIndex{}}:
      Range.zero_unbounded(
        Structural.ContainsFiber<4n,Candidate.U_of(b),Candidate.config(b),Source.d_int(),p>,
        Candidate.U_of(b),
        Structural.contains_fiber_key(4n,Candidate.U_of(b),Candidate.config(b),Source.d_int(),p))
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      +ep: {Candidate.o0_of(b) == p : Candidate.U_of(b)} =
        singleton_member_eq(Candidate.U_of(b),Candidate.o0_of(b),p,
          (%Equal.sym(Index.At(4n),Source.d_sing(),c,Views.some_idx_inj(4n,Source.d_sing(),c,hpar)) :
             Structural.InHead(4n,Candidate.U_of(b),Candidate.config(b),_,p)
           hp))
      config_mult_item(b,p,ep)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      Source.none_some_absurd(Index.At(4n),
        Range.InRange(Structural.ContainsFiber<4n,Candidate.U_of(b),Candidate.config(b),Source.d_base(),p>,
          Candidate.U_of(b),Structural.contains_fiber_key(4n,Candidate.U_of(b),Candidate.config(b),Source.d_base(),p),
          EffCore.row_mult(4n,Source.core(),Source.d_base())),c,hpar)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}:
      Index.absurd(
        Range.InRange(Structural.ContainsFiber<4n,Candidate.U_of(b),Candidate.config(b),
          Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}},p>,
          Candidate.U_of(b),Structural.contains_fiber_key(4n,Candidate.U_of(b),Candidate.config(b),
            Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}},p),
          EffCore.row_mult(4n,Source.core(),
            Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}})),emp)

def config_multiplicities(+b: Bool) ->
    Structural.Multiplicities(4n,Candidate.U_of(b),Source.core(),Candidate.config(b)):
  d => c => hpar => p => hp => config_mult_at(b,d,c,hpar,p,hp)

def config_local(+b: Bool) ->
    StructBridge.LocalConditions(4n,Candidate.U_of(b),Source.core(),Candidate.config(b)):
  (config_inherits(b),
   (config_parents(b),
    (config_references(b),
     (config_keys(b),
      config_multiplicities(b)))))

def config_local_copies(+k: Nat, +b: Bool) ->
    Structural.Copies(k,StructBridge.LocalConditions(4n,Candidate.U_of(b),Source.core(),Candidate.config(b))):
  match k:
    case 0n: Unit{}
    case 1n+p: (config_local(b),config_local_copies(p,b))

def config_local_model(+b: Bool) ->
    StructBridge.LocalIsModel(4n,Candidate.U_of(b),Source.core(),
      Interpret.interpret_code(4n,Candidate.U_of(b),Source.core(),Candidate.config(b))):
  InhLocal.local_model(4n,Candidate.U_of(b),Source.inh_core(),Candidate.config(b),
    Source.main_selected(),
    config_typed_copies(3n,b),
    config_admitted_copies(13n,b),
    config_local_copies(4n,b),
    config_batch_contains_heads(b),
    config_batch_deref_targets(b),
    config_batch_deref_targets(b))

def config_local_model_copies(+k: Nat, +b: Bool) ->
    Invariance.Copies(
      StructBridge.LocalIsModel(4n,Candidate.U_of(b),Source.core(),
        Interpret.interpret_code(4n,Candidate.U_of(b),Source.core(),Candidate.config(b))),k):
  match k:
    case 0n: Unit{}
    case 1n+p: (config_local_model(b),config_local_model_copies(p,b))

# Abstracts for ALL +b: Bool.
def sub_of_base_eq(+c: Index.At(4n),
    hsup: {EffCore.row_super(4n,Source.core(),c) == Some{Source.d_base()} : Maybe<&2,Index.At(4n)>}) ->
    {c == Source.d_item() : Index.At(4n)}:
  match c:
    case Index.ZeroIndex{}: Source.none_some_absurd(Index.At(4n),{Source.d_sing() == Source.d_item() : Index.At(4n)},Source.d_base(),hsup)
    case Index.NextIndex{Index.ZeroIndex{}}: Source.none_some_absurd(Index.At(4n),{Source.d_int() == Source.d_item() : Index.At(4n)},Source.d_base(),hsup)
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}: {==}
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      Source.none_some_absurd(Index.At(4n),{Source.d_base() == Source.d_item() : Index.At(4n)},Source.d_base(),hsup)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}:
      Index.absurd({Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}} == Source.d_item() : Index.At(4n)},emp)

def config_abstracts_at(+b: Bool, +d: Index.At(4n),
    hexp: {InhCore.explicit_abstract_at(4n,Source.inh_core(),d) == True{} : Bool}) ->
    (Structural.AbstractCoverAt(4n,Candidate.U_of(b),Source.core(),Candidate.config(b),d) &
     Structural.AbstractDisjointAt(4n,Candidate.U_of(b),Source.core(),Candidate.config(b),d)):
  match d:
    case Index.ZeroIndex{}:
      Index.absurd(Structural.AbstractCoverAt(4n,Candidate.U_of(b),Source.core(),Candidate.config(b),Source.d_sing()) &
        Structural.AbstractDisjointAt(4n,Candidate.U_of(b),Source.core(),Candidate.config(b),Source.d_sing()),Logic.false_true(hexp))
    case Index.NextIndex{Index.ZeroIndex{}}:
      Index.absurd(Structural.AbstractCoverAt(4n,Candidate.U_of(b),Source.core(),Candidate.config(b),Source.d_int()) &
        Structural.AbstractDisjointAt(4n,Candidate.U_of(b),Source.core(),Candidate.config(b),Source.d_int()),Logic.false_true(hexp))
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      Index.absurd(Structural.AbstractCoverAt(4n,Candidate.U_of(b),Source.core(),Candidate.config(b),Source.d_item()) &
        Structural.AbstractDisjointAt(4n,Candidate.U_of(b),Source.core(),Candidate.config(b),Source.d_item()),Logic.false_true(hexp))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      (x => hx => (Source.d_item(),({==},hx)),
       c => e => hc => he => hne => x => hcx => hex =>
         hne(Equal.trans(Index.At(4n),c,Source.d_item(),e,
           sub_of_base_eq(c,hc),Equal.sym(Index.At(4n),e,Source.d_item(),sub_of_base_eq(e,he)))))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}:
      Index.absurd(
        Structural.AbstractCoverAt(4n,Candidate.U_of(b),Source.core(),Candidate.config(b),
          Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}) &
        Structural.AbstractDisjointAt(4n,Candidate.U_of(b),Source.core(),Candidate.config(b),
          Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}),emp)

def config_abstracts(+b: Bool) -> InhCore.Abstracts(4n,Candidate.U_of(b),Source.inh_core(),Candidate.config(b)):
  d => hexp => config_abstracts_at(b,d,hexp)

# Groups for ALL +b: Bool (every declaration has unrestricted 0..* group).
def config_groups_at(+b: Bool, +d: Index.At(4n),
    hnon: {InhCore.explicit_abstract_at(4n,Source.inh_core(),d) == False{} : Bool}) ->
    GroupSupport.Holds(4n,Candidate.U_of(b),EffCore.core_family(4n,Source.core()),Candidate.config(b),d):
  match d:
    case Index.ZeroIndex{}:
      x => hx =>
        GroupSupport.GroupRangeBox{
          Range.zero_unbounded(
            GroupSupport.ChildObjectsFiber<4n,Candidate.U_of(b),EffCore.core_family(4n,Source.core()),
              Candidate.config(b),Source.d_sing(),x>,
            Candidate.U_of(b),
            GroupSupport.child_objects_key(4n,Candidate.U_of(b),EffCore.core_family(4n,Source.core()),
              Candidate.config(b),Source.d_sing(),x))}
    case Index.NextIndex{Index.ZeroIndex{}}:
      x => hx =>
        GroupSupport.GroupRangeBox{
          Range.zero_unbounded(
            GroupSupport.ChildObjectsFiber<4n,Candidate.U_of(b),EffCore.core_family(4n,Source.core()),
              Candidate.config(b),Source.d_int(),x>,
            Candidate.U_of(b),
            GroupSupport.child_objects_key(4n,Candidate.U_of(b),EffCore.core_family(4n,Source.core()),
              Candidate.config(b),Source.d_int(),x))}
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      x => hx =>
        GroupSupport.GroupRangeBox{
          Range.zero_unbounded(
            GroupSupport.ChildObjectsFiber<4n,Candidate.U_of(b),EffCore.core_family(4n,Source.core()),
              Candidate.config(b),Source.d_item(),x>,
            Candidate.U_of(b),
            GroupSupport.child_objects_key(4n,Candidate.U_of(b),EffCore.core_family(4n,Source.core()),
              Candidate.config(b),Source.d_item(),x))}
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      Index.absurd(
        GroupSupport.Holds(4n,Candidate.U_of(b),EffCore.core_family(4n,Source.core()),Candidate.config(b),Source.d_base()),
        Logic.false_true(Equal.sym(Bool,True{},False{},hnon)))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}:
      Index.absurd(
        GroupSupport.Holds(4n,Candidate.U_of(b),EffCore.core_family(4n,Source.core()),Candidate.config(b),
          Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}),emp)

def config_groups(+b: Bool) -> InhCore.Groups(4n,Candidate.U_of(b),Source.inh_core(),Candidate.config(b)):
  d => hnon => config_groups_at(b,d,hnon)

# DeclarationDisjoint for ALL +b: Bool.
def sing_and_int_box(+b: Bool, +x: Candidate.U_of(b),
    es: {Candidate.o0_of(b) == x : Candidate.U_of(b)},
    +bx: Vertex.Box<Z.Integer>,
    owned: {Candidate.encode_int_of(b,Vertex.unbox(Z.Integer,bx)) == x : Candidate.U_of(b)}) -> Empty:
  match bx:
    case Vertex.Box{n}:
      Candidate.atom_neq_int_of(b,Index.ZeroIndex{},n,
        Equal.trans(Candidate.U_of(b),Candidate.o0_of(b),x,Inr{n},es,
          Equal.sym(Candidate.U_of(b),Inr{n},x,owned)))

def sing_and_int_absurd(+b: Bool, +x: Candidate.U_of(b),
    hs: Structural.InHead(4n,Candidate.U_of(b),Candidate.config(b),Source.d_sing(),x),
    hi: Structural.InHead(4n,Candidate.U_of(b),Candidate.config(b),Source.d_int(),x)) -> Empty:
  +es: {Candidate.o0_of(b) == x : Candidate.U_of(b)} =
    singleton_member_eq(Candidate.U_of(b),Candidate.o0_of(b),x,hs)
  with_member_poly(Candidate.U_of(b),R.domain(Candidate.U_of(b),Candidate.integers_of(b)),x,Empty,hi,
    bx => owned => sing_and_int_box(b,x,es,bx,owned))

def sing_and_item_absurd(+b: Bool, +x: Candidate.U_of(b),
    hs: Structural.InHead(4n,Candidate.U_of(b),Candidate.config(b),Source.d_sing(),x),
    ht: Structural.Member<Candidate.U_of(b),Candidate.item_head(b),x>) -> Empty:
  match b:
    case False{}: empty_member_absurd(Candidate.U_false(),Empty,x,ht)
    case True{}:
      Candidate.o0_neq_o1_true(
        Equal.trans(Candidate.U_true(),Candidate.o0_true(),x,Candidate.o1_true(),
          singleton_member_eq(Candidate.U_true(),Candidate.o0_true(),x,hs),
          Equal.sym(Candidate.U_true(),Candidate.o1_true(),x,
            singleton_member_eq(Candidate.U_true(),Candidate.o1_true(),x,ht))))

def int_and_item_box(+x: Candidate.U_true(),
    et: {Candidate.o1_true() == x : Candidate.U_true()},
    +bx: Vertex.Box<Z.Integer>,
    owned: {Candidate.encode_int_of(True{},Vertex.unbox(Z.Integer,bx)) == x : Candidate.U_true()}) -> Empty:
  match bx:
    case Vertex.Box{n}:
      Candidate.int_neq_atom_of(True{},n,Index.NextIndex{Index.ZeroIndex{}},
        Equal.trans(Candidate.U_true(),Inr{n},x,Candidate.o1_true(),owned,
          Equal.sym(Candidate.U_true(),Candidate.o1_true(),x,et)))

def int_and_item_absurd(+b: Bool, +x: Candidate.U_of(b),
    hi: Structural.InHead(4n,Candidate.U_of(b),Candidate.config(b),Source.d_int(),x),
    ht: Structural.Member<Candidate.U_of(b),Candidate.item_head(b),x>) -> Empty:
  match b:
    case False{}: empty_member_absurd(Candidate.U_false(),Empty,x,ht)
    case True{}:
      +et: {Candidate.o1_true() == x : Candidate.U_true()} =
        singleton_member_eq(Candidate.U_true(),Candidate.o1_true(),x,ht)
      with_member_poly(Candidate.U_true(),R.domain(Candidate.U_true(),Candidate.integers_true()),x,Empty,hi,
        bx => owned => int_and_item_box(x,et,bx,owned))

def config_disjoint_at(+b: Bool, +d: Index.At(4n), +e: Index.At(4n), +x: Candidate.U_of(b),
    hd: Structural.InHead(4n,Candidate.U_of(b),Candidate.config(b),d,x),
    he: Structural.InHead(4n,Candidate.U_of(b),Candidate.config(b),e,x)) ->
    Either<&2,&2,EffCore.Ancestor<4n,Source.core(),d,e>,EffCore.Ancestor<4n,Source.core(),e,d>>:
  match d:
    case Index.ZeroIndex{}:
      match e:
        case Index.ZeroIndex{}: Inl{EffCore.ancestor_decide_sound(4n,Source.core(),Source.d_sing(),Source.d_sing(),{==})}
        case Index.NextIndex{Index.ZeroIndex{}}:
          Index.absurd(Either<&2,&2,EffCore.Ancestor<4n,Source.core(),Source.d_sing(),Source.d_int()>,EffCore.Ancestor<4n,Source.core(),Source.d_int(),Source.d_sing()>>,
            sing_and_int_absurd(b,x,hd,he))
        case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
          Index.absurd(Either<&2,&2,EffCore.Ancestor<4n,Source.core(),Source.d_sing(),Source.d_item()>,EffCore.Ancestor<4n,Source.core(),Source.d_item(),Source.d_sing()>>,
            sing_and_item_absurd(b,x,hd,he))
        case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
          Index.absurd(Either<&2,&2,EffCore.Ancestor<4n,Source.core(),Source.d_sing(),Source.d_base()>,EffCore.Ancestor<4n,Source.core(),Source.d_base(),Source.d_sing()>>,
            sing_and_item_absurd(b,x,hd,he))
        case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp2}}}}:
          Index.absurd(Either<&2,&2,EffCore.Ancestor<4n,Source.core(),Source.d_sing(),Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp2}}}}>,EffCore.Ancestor<4n,Source.core(),Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp2}}}},Source.d_sing()>>,emp2)
    case Index.NextIndex{Index.ZeroIndex{}}:
      match e:
        case Index.ZeroIndex{}:
          Index.absurd(Either<&2,&2,EffCore.Ancestor<4n,Source.core(),Source.d_int(),Source.d_sing()>,EffCore.Ancestor<4n,Source.core(),Source.d_sing(),Source.d_int()>>,
            sing_and_int_absurd(b,x,he,hd))
        case Index.NextIndex{Index.ZeroIndex{}}: Inl{EffCore.ancestor_decide_sound(4n,Source.core(),Source.d_int(),Source.d_int(),{==})}
        case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
          Index.absurd(Either<&2,&2,EffCore.Ancestor<4n,Source.core(),Source.d_int(),Source.d_item()>,EffCore.Ancestor<4n,Source.core(),Source.d_item(),Source.d_int()>>,
            int_and_item_absurd(b,x,hd,he))
        case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
          Index.absurd(Either<&2,&2,EffCore.Ancestor<4n,Source.core(),Source.d_int(),Source.d_base()>,EffCore.Ancestor<4n,Source.core(),Source.d_base(),Source.d_int()>>,
            int_and_item_absurd(b,x,hd,he))
        case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp2}}}}:
          Index.absurd(Either<&2,&2,EffCore.Ancestor<4n,Source.core(),Source.d_int(),Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp2}}}}>,EffCore.Ancestor<4n,Source.core(),Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp2}}}},Source.d_int()>>,emp2)
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      match e:
        case Index.ZeroIndex{}:
          Index.absurd(Either<&2,&2,EffCore.Ancestor<4n,Source.core(),Source.d_item(),Source.d_sing()>,EffCore.Ancestor<4n,Source.core(),Source.d_sing(),Source.d_item()>>,
            sing_and_item_absurd(b,x,he,hd))
        case Index.NextIndex{Index.ZeroIndex{}}:
          Index.absurd(Either<&2,&2,EffCore.Ancestor<4n,Source.core(),Source.d_item(),Source.d_int()>,EffCore.Ancestor<4n,Source.core(),Source.d_int(),Source.d_item()>>,
            int_and_item_absurd(b,x,he,hd))
        case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
          Inl{EffCore.ancestor_decide_sound(4n,Source.core(),Source.d_item(),Source.d_item(),{==})}
        case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
          Inl{EffCore.ancestor_decide_sound(4n,Source.core(),Source.d_item(),Source.d_base(),{==})}
        case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp2}}}}:
          Index.absurd(Either<&2,&2,EffCore.Ancestor<4n,Source.core(),Source.d_item(),Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp2}}}}>,EffCore.Ancestor<4n,Source.core(),Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp2}}}},Source.d_item()>>,emp2)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      match e:
        case Index.ZeroIndex{}:
          Index.absurd(Either<&2,&2,EffCore.Ancestor<4n,Source.core(),Source.d_base(),Source.d_sing()>,EffCore.Ancestor<4n,Source.core(),Source.d_sing(),Source.d_base()>>,
            sing_and_item_absurd(b,x,he,hd))
        case Index.NextIndex{Index.ZeroIndex{}}:
          Index.absurd(Either<&2,&2,EffCore.Ancestor<4n,Source.core(),Source.d_base(),Source.d_int()>,EffCore.Ancestor<4n,Source.core(),Source.d_int(),Source.d_base()>>,
            int_and_item_absurd(b,x,he,hd))
        case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
          Inr{EffCore.ancestor_decide_sound(4n,Source.core(),Source.d_item(),Source.d_base(),{==})}
        case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
          Inl{EffCore.ancestor_decide_sound(4n,Source.core(),Source.d_base(),Source.d_base(),{==})}
        case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp2}}}}:
          Index.absurd(Either<&2,&2,EffCore.Ancestor<4n,Source.core(),Source.d_base(),Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp2}}}}>,EffCore.Ancestor<4n,Source.core(),Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp2}}}},Source.d_base()>>,emp2)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp1}}}}:
      Index.absurd(Either<&2,&2,EffCore.Ancestor<4n,Source.core(),Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp1}}}},e>,EffCore.Ancestor<4n,Source.core(),e,Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp1}}}}>>,emp1)

def config_disjoint(+b: Bool) ->
    Structural.DeclarationDisjoint(4n,Candidate.U_of(b),Source.core(),Candidate.config(b)):
  d => e => x => hd => he => config_disjoint_at(b,d,e,x,hd,he)

# [proof->req~clafer-constraint-preservation~1]
def config_satisfies(+b: Bool) ->
    InhCore.Satisfies<4n,Candidate.U_of(b),Source.inh_core(),Candidate.config(b)>:
  InhCore.Satisfies{
    config_typed(b),
    config_rooted(b),
    config_local(b),
    config_abstracts(b),
    config_groups(b),
    config_disjoint(b)
  }

# IntegerClause & Admissible for ALL +b: Bool.
def config_integer_clause_at(+b: Bool, +c: Index.At(4n),
    hp: {Syntax.origin(Occurrence.declaration(Source.ast(),c)) == Syntax.Primitive{Syntax.IntDomain{}} : Syntax.Origin},
    +obj: Vertex.Code<Candidate.U_of(b)>,
    obj_eq: Adm.GraphVertexAt(Occurrence.At(Source.ast()),Adm.RoleMapId(Source.ast(),Source.d_sing()),
      Vertex.Code<Candidate.U_of(b)>,Arrow.Code<Candidate.U_of(b)>,
      StructBridge.interpret_ast_code(Source.ast(),Source.d_sing(),Candidate.U_of(b),Candidate.config(b)),c,obj)) ->
    Vertex.SameExtent(Candidate.U_of(b),obj,R.domain(Candidate.U_of(b),Candidate.integers_of(b))):
  match c:
    case Index.ZeroIndex{}:
      non_prim_origin_absurd(Vertex.SameExtent(Candidate.U_of(b),obj,R.domain(Candidate.U_of(b),Candidate.integers_of(b))),
        Syntax.SyntheticRoot{},{==},hp)
    case Index.NextIndex{Index.ZeroIndex{}}:
      Invariance.same_extent_of_vertex_eq(Candidate.U_of(b),obj,R.domain(Candidate.U_of(b),Candidate.integers_of(b)),
        Equal.sym(Vertex.Code<Candidate.U_of(b)>,R.domain(Candidate.U_of(b),Candidate.integers_of(b)),obj,obj_eq))
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      non_prim_origin_absurd(Vertex.SameExtent(Candidate.U_of(b),obj,R.domain(Candidate.U_of(b),Candidate.integers_of(b))),
        Syntax.User{},{==},hp)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      non_prim_origin_absurd(Vertex.SameExtent(Candidate.U_of(b),obj,R.domain(Candidate.U_of(b),Candidate.integers_of(b))),
        Syntax.User{},{==},hp)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}:
      Index.absurd(Vertex.SameExtent(Candidate.U_of(b),obj,R.domain(Candidate.U_of(b),Candidate.integers_of(b))),emp)

def config_integer_clause(+b: Bool) ->
    Adm.IntegerClause(Source.ast(),Source.d_sing(),Candidate.U_of(b),Candidate.integers_of(b),
      StructBridge.interpret_ast_code(Source.ast(),Source.d_sing(),Candidate.U_of(b),Candidate.config(b))):
  c => hp => obj => obj_eq => config_integer_clause_at(b,c,hp,obj,obj_eq)

def config_integer_clause_copies(+k: Nat, +b: Bool) ->
    Invariance.Copies(
      Adm.IntegerClause(Source.ast(),Source.d_sing(),Candidate.U_of(b),Candidate.integers_of(b),
        StructBridge.interpret_ast_code(Source.ast(),Source.d_sing(),Candidate.U_of(b),Candidate.config(b))),k):
  match k:
    case 0n: Unit{}
    case 1n+p: (config_integer_clause(b),config_integer_clause_copies(p,b))

# [proof->req~clafer-constraint-preservation~1]
def config_admissible(+b: Bool) ->
    Adm.Admissible<Source.ast(),Source.d_sing(),Candidate.U_of(b),Candidate.integers_of(b),
      StructBridge.interpret_ast_code(Source.ast(),Source.d_sing(),Candidate.U_of(b),Candidate.config(b))>:
  Adm.admissible_of_core_local(Source.ast(),Source.d_sing(),Candidate.U_of(b),Candidate.integers_of(b),
    Candidate.config(b),config_local_model(b),config_integer_clause(b))

def config_admissible_oracle(+b: Bool) ->
    Adm.AdmissibleOracle(Source.ast(),Source.d_sing(),Candidate.U_of(b),Candidate.integers_of(b),
      StructBridge.interpret_ast_code(Source.ast(),Source.d_sing(),Candidate.U_of(b),Candidate.config(b))):
  Adm.admissible_of_core_local_oracle(Source.ast(),Source.d_sing(),Candidate.U_of(b),Candidate.integers_of(b),
    Candidate.config(b),k => config_local_model_copies(k,b),k => config_integer_clause_copies(k,b))

# ============================================================================
# Section 3: Support Resolution & Glued Declaration Witnesses (Witnesses 0–4)
# ============================================================================

def RepeatedMapsSameBoundArrow() -> Type:
  ({Source.e_head0() == Source.e_head1() : Support.Edge(Source.s0())} -> Empty) &
  {CompileBinding.bound_arrow(Source.ast(),Source.d_sing(),Source.hnodup(),Source.attachments(),Source.q0(),Source.e_head0()) ==
   CompileBinding.bound_arrow(Source.ast(),Source.d_sing(),Source.hnodup(),Source.attachments(),Source.q0(),Source.e_head1()) :
   Adm.RoleMapId(Source.ast(),Source.d_sing())}

# Witness 0 (1): repeated support maps e_head0 and e_head1 resolve to the exact
# same allocated compiled role map via Adm.bound_arrow_same_id.
# [proof->req~clafer-constraint-preservation~1]
def q0_repeated_maps_same_bound_arrow() -> RepeatedMapsSameBoundArrow():
  (eq => idx_eq_absurd(3n,Source.e_head0(),Source.e_head1(),{==},eq),
   Adm.bound_arrow_same_id(Source.ast(),Source.d_sing(),Source.hnodup(),Source.attachments(),
     Source.q0(),Source.e_head0(),Source.e_head1(),{==},{==}))

def VIntResolvesToPrimitiveInt() -> Type:
  {Syntax.origin(Occurrence.declaration(Source.ast(),
     CompileBinding.vertex(Source.ast(),Source.attachments(),Source.q0(),Source.v_int()))) ==
   Syntax.Primitive{Syntax.IntDomain{}} : Syntax.Origin} &
  {CompileBinding.vertex(Source.ast(),Source.attachments(),Source.q0(),Source.v_int()) ==
   Source.d_int() : Occurrence.At(Source.ast())}

# Witness 1 (1): isolated integer-annotated vertex v_int resolves to the actual
# primitive int declaration d_int via Adm.vertex_integer.
# [proof->req~clafer-constraint-preservation~1]
def v_int_resolves_to_primitive_int() -> VIntResolvesToPrimitiveInt():
  (Adm.vertex_integer(Source.ast(),Source.hnodup(),Source.attachments(),Source.q0(),Source.v_int(),{==}),
   {==})

def Q0ContextResolvesToDSing() -> Type:
  {CompileBinding.vertex(Source.ast(),Source.attachments(),Source.q0(),Support.context(Source.s0())) ==
   Source.d_sing() : Occurrence.At(Source.ast())} &
  {CompileBinding.vertex(Source.ast(),Source.attachments(),Source.q0(),
     Support.context(CompileBinding.support_at(Source.ast(),Source.attachments(),Source.q0()))) ==
   CompileInput.constraint_owner(Source.ast(),Source.q0()) : Occurrence.At(Source.ast())}

# Witness 2 (1): q0's support context vertex resolves to d_sing and matches the
# constraint owner via CompileBinding.binding_context.
# [proof->req~clafer-constraint-preservation~1]
def q0_context_resolves_to_d_sing() -> Q0ContextResolvesToDSing():
  ({==},
   CompileBinding.binding_context(Source.ast(),Source.hnodup(),Source.attachments(),
     Source.q0(),Source.ctx_resolved(Source.q0())))

# Witness 3 (1): q0's promoted and translated occurrence is declared in the
# glued realized FormalCD bank via Bridge.glued_constraint_declared.
# [proof->req~clafer-constraint-preservation~1]
def q0_declared_in_glued() ->
    Bridge.GluedConstraintDeclared(Source.ast(),Source.d_sing(),Source.hnodup(),Source.attachments(),Source.q0()):
  Bridge.glued_constraint_declared(Source.ast(),Source.d_sing(),Source.hnodup(),Source.attachments(),Source.q0())

# Witness 4 (1): config(True{}) is Admissible.
# [proof->req~clafer-constraint-preservation~1]
def config_true_admissible() ->
    Adm.Admissible<Source.ast(),Source.d_sing(),Candidate.U_true(),Candidate.integers_true(),
      StructBridge.interpret_ast_code(Source.ast(),Source.d_sing(),Candidate.U_true(),Candidate.config(True{}))>:
  config_admissible(True{})

# ============================================================================
# Section 4: Source Truth & Whole-Model Correspondence on config(True{}) (Witnesses 5–6)
# ============================================================================

def transport_contains(-U: Data, -v1: Vertex.Code<U>, -v2: Vertex.Code<U>,
    eq: {v1 == v2 : Vertex.Code<U>}, -u: U, hx: Vertex.Contains(U,v1,u)) -> Vertex.Contains(U,v2,u):
  %eq : Vertex.Contains(U,_,u)
  hx

def transport_traversal(-U: Data, -a1: Arrow.Code<U>, -a2: Arrow.Code<U>,
    eq: {a1 == a2 : Arrow.Code<U>}, -x: U, -y: U,
    tr: Navigation.ArrowTraversal(U,a1,x,y)) -> Navigation.ArrowTraversal(U,a2,x,y):
  %eq : Navigation.ArrowTraversal(U,_,x,y)
  tr

def head0_arrow_of(+b: Bool) -> Arrow.Code<Candidate.U_of(b)>:
  Interpret.head_arrow(4n,Candidate.U_of(b),Source.core(),Candidate.config(b),Source.d_item())

def rlink_true() ->
    Interpret.RestrictedLink<Candidate.U_true(),
      Candidate.singleton_vcode(Candidate.U_true(),Candidate.o0_true()),
      Candidate.singleton_vcode(Candidate.U_true(),Candidate.o1_true()),
      Candidate.singleton_pair_vcode(Candidate.U_true(),Candidate.o0_true(),Candidate.o1_true())>:
  Interpret.RestrictedLink{
    Vertex.Box{Unit{}},
    Vertex.Box{Unit{}},
    Candidate.o0_true(),
    Candidate.o1_true(),
    {==},
    {==},
    singleton_member(Pair.LinkPair<Candidate.U_true(),Candidate.U_true()>,
      Pair.LinkPair{Candidate.o0_true(),Candidate.o1_true()})
  }

def trav_true() ->
    Navigation.ArrowTraversal(Candidate.U_true(),head0_arrow_of(True{}),Candidate.o0_true(),Candidate.o1_true()):
  Image.Traversal{Vertex.Box{rlink_true()},Vertex.Box{Unit{}},Vertex.Box{Unit{}},{==},{==},{==},{==}}

def traversal_to_target_member(-U: Data, -src: Vertex.Code<U>, -dst: Vertex.Code<U>,
    -H: Data, -q: Raw.Code<Vertex.Carrier(U,src),Vertex.Carrier(U,dst),H>,
    -x: U, -y: U,
    tr: Image.Traversal<U,Vertex.Carrier(U,src),Vertex.Carrier(U,dst),H,
          q,Vertex.embedding(U,src),Vertex.embedding(U,dst),x,y>) ->
    Structural.Member<U,dst,y>:
  match tr:
    case Image.Traversal{h,a,b,hs,ht,fe,te}:
      Structural.Member{b,te}

def trav_true_target_eq(+x: Candidate.U_true(), +y: Candidate.U_true(),
    tr: Navigation.ArrowTraversal(Candidate.U_true(),head0_arrow_of(True{}),x,y)) ->
    {Candidate.o1_true() == y : Candidate.U_true()}:
  singleton_member_eq(Candidate.U_true(),Candidate.o1_true(),y,
    traversal_to_target_member(Candidate.U_true(),
      Arrow.source(Candidate.U_true(),head0_arrow_of(True{})),
      Arrow.target(Candidate.U_true(),head0_arrow_of(True{})),
      Arrow.Head(Candidate.U_true(),head0_arrow_of(True{})),
      Arrow.span(Candidate.U_true(),head0_arrow_of(True{})),
      x,y,tr))

def cast_trav_true_y(+y: Candidate.U_true(), eq_y: {Candidate.o1_true() == y : Candidate.U_true()}) ->
    Navigation.ArrowTraversal(Candidate.U_true(),head0_arrow_of(True{}),Candidate.o0_true(),y):
  %eq_y : Navigation.ArrowTraversal(Candidate.U_true(),head0_arrow_of(True{}),Candidate.o0_true(),_)
  trav_true()

def Q0ImagePred(+b: Bool, +m: Binding.ModelCode<Source.s0(),Candidate.U_of(b)>,
    +x0: Candidate.U_of(b), y: Candidate.U_of(b)) -> Type:
  Collection.RelImage(Candidate.U_of(b),
    u => Collection.SingletonObj(Candidate.U_of(b),x0,u),
    a => c => Collection.AmbientRel(Candidate.U_of(b),Binding.arrow_at(Source.s0(),Candidate.U_of(b),m,Source.e_head0()),a,c),
    y)

def image_true_to_singleton(+m: Binding.ModelCode<Source.s0(),Candidate.U_true()>,
    +arr_eq: {Binding.arrow_at(Source.s0(),Candidate.U_true(),m,Source.e_head0()) == head0_arrow_of(True{}) :
      Arrow.Code<Candidate.U_true()>},
    +y: Candidate.U_true(), img: Q0ImagePred(True{},m,Candidate.o0_true(),y)) ->
    Collection.SingletonObj(Candidate.U_true(),Candidate.o1_true(),y):
  match img:
    case (+u,(eq_u,tr)):
      trav_true_target_eq(u,y,
        transport_traversal(Candidate.U_true(),
          Binding.arrow_at(Source.s0(),Candidate.U_true(),m,Source.e_head0()),
          head0_arrow_of(True{}),arr_eq,u,y,tr))

def singleton_to_image_true(+m: Binding.ModelCode<Source.s0(),Candidate.U_true()>,
    +arr_eq: {Binding.arrow_at(Source.s0(),Candidate.U_true(),m,Source.e_head0()) == head0_arrow_of(True{}) :
      Arrow.Code<Candidate.U_true()>},
    +y: Candidate.U_true(), eq_y: Collection.SingletonObj(Candidate.U_true(),Candidate.o1_true(),y)) ->
    Q0ImagePred(True{},m,Candidate.o0_true(),y):
  (Candidate.o0_true(),
   ({==},
    transport_traversal(Candidate.U_true(),
      head0_arrow_of(True{}),
      Binding.arrow_at(Source.s0(),Candidate.U_true(),m,Source.e_head0()),
      Equal.sym(Arrow.Code<Candidate.U_true()>,
        Binding.arrow_at(Source.s0(),Candidate.U_true(),m,Source.e_head0()),
        head0_arrow_of(True{}),arr_eq),
      Candidate.o0_true(),y,cast_trav_true_y(y,eq_y))))

def vec_image_true_to_singleton(+m: Binding.ModelCode<Source.s0(),Candidate.U_true()>,
    +arr_eq: {Binding.arrow_at(Source.s0(),Candidate.U_true(),m,Source.e_head0()) == head0_arrow_of(True{}) :
      Arrow.Code<Candidate.U_true()>},
    +k: Nat, +ys: Finite.Vec(Candidate.U_true(),k),
    all: Collection.VecAll(Candidate.U_true(),Q0ImagePred(True{},m,Candidate.o0_true()),k,ys)) ->
    Collection.VecAll(Candidate.U_true(),Collection.SingletonObj(Candidate.U_true(),Candidate.o1_true()),k,ys):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match ys:
        case Finite.Cell{y,yt}:
          match all:
            case (hd,tl):
              (image_true_to_singleton(m,arr_eq,y,hd),
               vec_image_true_to_singleton(m,arr_eq,p,yt,tl))

def vec_singleton_to_image_true(+m: Binding.ModelCode<Source.s0(),Candidate.U_true()>,
    +arr_eq: {Binding.arrow_at(Source.s0(),Candidate.U_true(),m,Source.e_head0()) == head0_arrow_of(True{}) :
      Arrow.Code<Candidate.U_true()>},
    +k: Nat, +ys: Finite.Vec(Candidate.U_true(),k),
    all: Collection.VecAll(Candidate.U_true(),Collection.SingletonObj(Candidate.U_true(),Candidate.o1_true()),k,ys)) ->
    Collection.VecAll(Candidate.U_true(),Q0ImagePred(True{},m,Candidate.o0_true()),k,ys):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match ys:
        case Finite.Cell{y,yt}:
          match all:
            case (hd,tl):
              (singleton_to_image_true(m,arr_eq,y,hd),
               vec_singleton_to_image_true(m,arr_eq,p,yt,tl))

def image_true_card_one(+m: Binding.ModelCode<Source.s0(),Candidate.U_true()>,
    +arr_eq: {Binding.arrow_at(Source.s0(),Candidate.U_true(),m,Source.e_head0()) == head0_arrow_of(True{}) :
      Arrow.Code<Candidate.U_true()>}) ->
    Collection.HasCard(Candidate.U_true(),Q0ImagePred(True{},m,Candidate.o0_true()),1n):
  Collection.has_card_congr(Candidate.U_true(),
    Collection.SingletonObj(Candidate.U_true(),Candidate.o1_true()),
    Q0ImagePred(True{},m,Candidate.o0_true()),1n,
    (k => ys => all => vec_singleton_to_image_true(m,arr_eq,k,ys,all),
     k => ys => all => vec_image_true_to_singleton(m,arr_eq,k,ys,all)),
    Collection.has_card_one_of_singleton(Candidate.U_true(),Candidate.o1_true()))

def holds_q0_at_o0_true(+m: Binding.ModelCode<Source.s0(),Candidate.U_true()>,
    +arr_eq: {Binding.arrow_at(Source.s0(),Candidate.U_true(),m,Source.e_head0()) == head0_arrow_of(True{}) :
      Arrow.Code<Candidate.U_true()>}) ->
    Denotation.Holds(Candidate.U_true(),Source.s0(),Candidate.integers_true(),m,[],
      Env.closed(Candidate.U_true(),Source.s0(),Candidate.o0_true()),Source.body0()):
  (Z.Nonnegative{0n},(Z.Nonnegative{1n},({==},(image_true_card_one(m,arr_eq),{==}))))

def holds_q0_at_x_true(+m: Binding.ModelCode<Source.s0(),Candidate.U_true()>,
    +arr_eq: {Binding.arrow_at(Source.s0(),Candidate.U_true(),m,Source.e_head0()) == head0_arrow_of(True{}) :
      Arrow.Code<Candidate.U_true()>},
    +x: Candidate.U_true(), eq_x: {Candidate.o0_true() == x : Candidate.U_true()}) ->
    Denotation.Holds(Candidate.U_true(),Source.s0(),Candidate.integers_true(),m,[],
      Env.closed(Candidate.U_true(),Source.s0(),x),Source.body0()):
  %eq_x : Denotation.Holds(Candidate.U_true(),Source.s0(),Candidate.integers_true(),m,[],
            Env.closed(Candidate.U_true(),Source.s0(),_),Source.body0())
  holds_q0_at_o0_true(m,arr_eq)

def ast_vertex_eq_to_eq(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<EffCore.entry_count(ast),U>,
    +c: Occurrence.At(ast), -v: Vertex.Code<U>,
    eq: Adm.VertexEqAt(ast,rf,U,StructBridge.interpret_ast_code(ast,rf,U,s),c,v)) ->
    {v == Structural.head_fn_at(EffCore.entry_count(ast),U,s,c) : Vertex.Code<U>}:
  eq

def ast_edge_eq_to_eq(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<EffCore.entry_count(ast),U>,
    +a: Adm.RoleMapId(ast,rf), -arr: Arrow.Code<U>,
    eq: Adm.EdgeEqAt(ast,rf,U,StructBridge.interpret_ast_code(ast,rf,U,s),a,arr)) ->
    {arr == Interpret.interpret_edge(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s,
              StructBridge.ast_to_core_edge(ast,rf,a)) : Arrow.Code<U>}:
  eq

def config_true_q0_holds_at(+x: Candidate.U_true(),
    hx: Vertex.Contains(Candidate.U_true(),
          Binding.obj_at(Source.s0(),Candidate.U_true(),
            Adm.support_model_code(Source.ast(),Source.d_sing(),Source.hnodup(),Source.attachments(),
              Candidate.U_true(),
              StructBridge.interpret_ast_code(Source.ast(),Source.d_sing(),Candidate.U_true(),Candidate.config(True{})),
              Adm.interpret_ast_endpoints(Source.ast(),Source.d_sing(),Candidate.U_true(),Candidate.config(True{})),
              Source.q0()),
            Source.v_sing()),
          x)) ->
    Denotation.Holds(Candidate.U_true(),Source.s0(),Candidate.integers_true(),
      Adm.support_model_code(Source.ast(),Source.d_sing(),Source.hnodup(),Source.attachments(),
        Candidate.U_true(),
        StructBridge.interpret_ast_code(Source.ast(),Source.d_sing(),Candidate.U_true(),Candidate.config(True{})),
        Adm.interpret_ast_endpoints(Source.ast(),Source.d_sing(),Candidate.U_true(),Candidate.config(True{})),
        Source.q0()),
      [],Env.closed(Candidate.U_true(),Source.s0(),x),Source.body0()):
  holds_q0_at_x_true(
    Adm.support_model_code(Source.ast(),Source.d_sing(),Source.hnodup(),Source.attachments(),
      Candidate.U_true(),
      StructBridge.interpret_ast_code(Source.ast(),Source.d_sing(),Candidate.U_true(),Candidate.config(True{})),
      Adm.interpret_ast_endpoints(Source.ast(),Source.d_sing(),Candidate.U_true(),Candidate.config(True{})),
      Source.q0()),
    ast_edge_eq_to_eq(Source.ast(),Source.d_sing(),Candidate.U_true(),Candidate.config(True{}),
      CompileBinding.bound_arrow(Source.ast(),Source.d_sing(),Source.hnodup(),Source.attachments(),Source.q0(),Source.e_head0()),
      Binding.arrow_at(Source.s0(),Candidate.U_true(),
        Adm.support_model_code(Source.ast(),Source.d_sing(),Source.hnodup(),Source.attachments(),
          Candidate.U_true(),
          StructBridge.interpret_ast_code(Source.ast(),Source.d_sing(),Candidate.U_true(),Candidate.config(True{})),
          Adm.interpret_ast_endpoints(Source.ast(),Source.d_sing(),Candidate.U_true(),Candidate.config(True{})),
          Source.q0()),
        Source.e_head0()),
      Adm.support_arrow_eq_m(Source.ast(),Source.d_sing(),Source.hnodup(),Source.attachments(),
        Candidate.U_true(),
        StructBridge.interpret_ast_code(Source.ast(),Source.d_sing(),Candidate.U_true(),Candidate.config(True{})),
        Adm.interpret_ast_endpoints(Source.ast(),Source.d_sing(),Candidate.U_true(),Candidate.config(True{})),
        Source.q0(),Source.e_head0())),
    x,
    singleton_member_eq(Candidate.U_true(),Candidate.o0_true(),x,
      Structural.contains_to_member(Candidate.U_true(),
        Candidate.singleton_vcode(Candidate.U_true(),Candidate.o0_true()),x,
        transport_contains(Candidate.U_true(),
          Binding.obj_at(Source.s0(),Candidate.U_true(),
            Adm.support_model_code(Source.ast(),Source.d_sing(),Source.hnodup(),Source.attachments(),
              Candidate.U_true(),
              StructBridge.interpret_ast_code(Source.ast(),Source.d_sing(),Candidate.U_true(),Candidate.config(True{})),
              Adm.interpret_ast_endpoints(Source.ast(),Source.d_sing(),Candidate.U_true(),Candidate.config(True{})),
              Source.q0()),
            Source.v_sing()),
          Candidate.singleton_vcode(Candidate.U_true(),Candidate.o0_true()),
          ast_vertex_eq_to_eq(Source.ast(),Source.d_sing(),Candidate.U_true(),Candidate.config(True{}),
            CompileBinding.vertex(Source.ast(),Source.attachments(),Source.q0(),Source.v_sing()),
            Binding.obj_at(Source.s0(),Candidate.U_true(),
              Adm.support_model_code(Source.ast(),Source.d_sing(),Source.hnodup(),Source.attachments(),
                Candidate.U_true(),
                StructBridge.interpret_ast_code(Source.ast(),Source.d_sing(),Candidate.U_true(),Candidate.config(True{})),
                Adm.interpret_ast_endpoints(Source.ast(),Source.d_sing(),Candidate.U_true(),Candidate.config(True{})),
                Source.q0()),
              Source.v_sing()),
            Adm.support_obj_eq_m(Source.ast(),Source.d_sing(),Source.hnodup(),Source.attachments(),
              Candidate.U_true(),
              StructBridge.interpret_ast_code(Source.ast(),Source.d_sing(),Candidate.U_true(),Candidate.config(True{})),
              Adm.interpret_ast_endpoints(Source.ast(),Source.d_sing(),Candidate.U_true(),Candidate.config(True{})),
              Source.q0(),Source.v_sing())),
          x,hx))))

def config_true_q0_holds() ->
    Predicate.ConstraintHolds(Candidate.U_true(),
      CompileInput.constraint_at(Source.ast(),Source.attachments(),Source.q0()),
      Source.domains(Source.q0()),Candidate.integers_true(),
      Adm.support_model_code(Source.ast(),Source.d_sing(),Source.hnodup(),Source.attachments(),
        Candidate.U_true(),
        StructBridge.interpret_ast_code(Source.ast(),Source.d_sing(),Candidate.U_true(),Candidate.config(True{})),
        Adm.interpret_ast_endpoints(Source.ast(),Source.d_sing(),Candidate.U_true(),Candidate.config(True{})),
        Source.q0())):
  x => hx => config_true_q0_holds_at(x,hx)

def transport_constraint_holds_q(+q: CompileInput.ConstraintId<Source.ast()>,
    eq: {Source.q0() == q : CompileInput.ConstraintId<Source.ast()>},
    h0: Predicate.ConstraintHolds(Candidate.U_true(),
          CompileInput.constraint_at(Source.ast(),Source.attachments(),Source.q0()),
          Source.domains(Source.q0()),Candidate.integers_true(),
          Adm.support_model_code(Source.ast(),Source.d_sing(),Source.hnodup(),Source.attachments(),
            Candidate.U_true(),
            StructBridge.interpret_ast_code(Source.ast(),Source.d_sing(),Candidate.U_true(),Candidate.config(True{})),
            Adm.interpret_ast_endpoints(Source.ast(),Source.d_sing(),Candidate.U_true(),Candidate.config(True{})),
            Source.q0()))) ->
    Predicate.ConstraintHolds(Candidate.U_true(),
      CompileInput.constraint_at(Source.ast(),Source.attachments(),q),
      Source.domains(q),Candidate.integers_true(),
      Adm.support_model_code(Source.ast(),Source.d_sing(),Source.hnodup(),Source.attachments(),
        Candidate.U_true(),
        StructBridge.interpret_ast_code(Source.ast(),Source.d_sing(),Candidate.U_true(),Candidate.config(True{})),
        Adm.interpret_ast_endpoints(Source.ast(),Source.d_sing(),Candidate.U_true(),Candidate.config(True{})),
        q)):
  %eq : Predicate.ConstraintHolds(Candidate.U_true(),
          CompileInput.constraint_at(Source.ast(),Source.attachments(),_),
          Source.domains(_),Candidate.integers_true(),
          Adm.support_model_code(Source.ast(),Source.d_sing(),Source.hnodup(),Source.attachments(),
            Candidate.U_true(),
            StructBridge.interpret_ast_code(Source.ast(),Source.d_sing(),Candidate.U_true(),Candidate.config(True{})),
            Adm.interpret_ast_endpoints(Source.ast(),Source.d_sing(),Candidate.U_true(),Candidate.config(True{})),
            _))
  h0

# Witness 5 (1): config(True{}) satisfies independent SourceHolds.
# [proof->req~clafer-constraint-preservation~1]
def config_true_source_holds() ->
    Bridge.ConfigSourceHolds(Source.ast(),Source.d_sing(),Source.hnodup(),Source.attachments(),
      Source.domains,Candidate.U_true(),Candidate.integers_true(),Candidate.config(True{})):
  q =>
    transport_constraint_holds_q(q,
      Equal.sym(CompileInput.ConstraintId<Source.ast()>,q,Source.q0(),Source.q0_unique(q)),
      config_true_q0_holds())

def ConfigWholeModel(+b: Bool) -> Type:
  Structural.Typed(4n,Candidate.U_of(b),Source.core(),Candidate.config(b)) &
  (Structural.Rooted(4n,Candidate.U_of(b),Source.core(),Candidate.config(b)) &
   (Structural.DeclarationDisjoint(4n,Candidate.U_of(b),Source.core(),Candidate.config(b)) &
    Bridge.GluedModelFor(Source.ast(),Source.d_sing(),Source.hnodup(),Source.attachments(),
      Source.domains,Candidate.U_of(b),Candidate.integers_of(b),Candidate.config(b))))

# Witness 6 (1): config(True{}) satisfies full glued realized whole-model
# correspondence via Bridge.whole_model_of.
# [proof->req~clafer-constraint-preservation~1]
def config_true_whole_model() -> ConfigWholeModel(True{}):
  Bridge.whole_model_of(Source.ast(),Source.d_sing(),Source.hnodup(),Source.attachments(),
    Source.domains,Candidate.U_true(),Candidate.integers_true(),Candidate.config(True{}),
    Source.main_selected(),
    Candidate.integers_valid_true(),
    config_admissible_oracle(True{}),
    config_model_admitted_oracle(True{}),
    config_typed_copies(3n,True{}),
    config_admitted_copies(13n,True{}),
    config_batch_contains_heads(True{}),
    config_batch_deref_targets(True{}),
    config_batch_deref_targets(True{}),
    d => config_bct(True{},d),
    config_local_copies(3n,True{}),
    (config_satisfies(True{}),config_true_source_holds()))

def extract_glued_model(+b: Bool, wm: ConfigWholeModel(b)) ->
    Bridge.GluedModelFor(Source.ast(),Source.d_sing(),Source.hnodup(),Source.attachments(),
      Source.domains,Candidate.U_of(b),Candidate.integers_of(b),Candidate.config(b)):
  match wm:
    case (ht,(hr,(hd,hm))): hm

# [proof->req~clafer-constraint-preservation~1]
def config_true_glued_model() ->
    Bridge.GluedModelFor(Source.ast(),Source.d_sing(),Source.hnodup(),Source.attachments(),
      Source.domains,Candidate.U_true(),Candidate.integers_true(),Candidate.config(True{})):
  extract_glued_model(True{},config_true_whole_model())

# ============================================================================
# Section 5: Separation on config(False{}) & bad_int_config (Witnesses 7–10)
# ============================================================================

def StructuralAndAdmissible(+b: Bool) -> Type:
  InhCore.Satisfies<4n,Candidate.U_of(b),Source.inh_core(),Candidate.config(b)> &
  Adm.Admissible<Source.ast(),Source.d_sing(),Candidate.U_of(b),Candidate.integers_of(b),
    StructBridge.interpret_ast_code(Source.ast(),Source.d_sing(),Candidate.U_of(b),Candidate.config(b))>

# [proof->req~clafer-constraint-preservation~1]
def config_structural_and_admissible(+b: Bool) -> StructuralAndAdmissible(b):
  (config_satisfies(b),config_admissible(b))

# Witness 7 (1): config(False{}) still satisfies InhCore.Satisfies & Admissible.
# [proof->req~clafer-constraint-preservation~1]
def config_false_satisfies_and_admissible() -> StructuralAndAdmissible(False{}):
  config_structural_and_admissible(False{})

# Shared refutation for any support model matching config(False{}) on v_sing and e_head0.
def trav_false_absurd(+x: Candidate.U_false(), +y: Candidate.U_false(),
    tr: Navigation.ArrowTraversal(Candidate.U_false(),head0_arrow_of(False{}),x,y)) -> Empty:
  empty_member_absurd(Candidate.U_false(),Empty,y,
    traversal_to_target_member(Candidate.U_false(),
      Arrow.source(Candidate.U_false(),head0_arrow_of(False{})),
      Arrow.target(Candidate.U_false(),head0_arrow_of(False{})),
      Arrow.Head(Candidate.U_false(),head0_arrow_of(False{})),
      Arrow.span(Candidate.U_false(),head0_arrow_of(False{})),
      x,y,tr))

def image_false_empty(+m: Binding.ModelCode<Source.s0(),Candidate.U_false()>,
    +arr_eq: {Binding.arrow_at(Source.s0(),Candidate.U_false(),m,Source.e_head0()) == head0_arrow_of(False{}) :
      Arrow.Code<Candidate.U_false()>},
    +y: Candidate.U_false(), img: Q0ImagePred(False{},m,Candidate.o0_false(),y)) -> Empty:
  match img:
    case (+u,(eq_u,tr)):
      trav_false_absurd(u,y,
        transport_traversal(Candidate.U_false(),
          Binding.arrow_at(Source.s0(),Candidate.U_false(),m,Source.e_head0()),
          head0_arrow_of(False{}),arr_eq,u,y,tr))

def lt_zero_zero_absurd(+a: Z.Integer, +n: Nat,
    eq_a: {Z.Nonnegative{0n} == a : Z.Integer},
    eq_n: {n == 0n : Nat},
    hlt: {Arith.lt_bool(a,Z.Nonnegative{n}) == True{} : Bool}) -> Empty:
  +hlt1: {Arith.lt_bool(Z.Nonnegative{0n},Z.Nonnegative{n}) == True{} : Bool} =
    %Equal.sym(Z.Integer,Z.Nonnegative{0n},a,eq_a) : {Arith.lt_bool(_,Z.Nonnegative{n}) == True{} : Bool}
    hlt
  +hlt2: {Arith.lt_bool(Z.Nonnegative{0n},Z.Nonnegative{0n}) == True{} : Bool} =
    %eq_n : {Arith.lt_bool(Z.Nonnegative{0n},Z.Nonnegative{_}) == True{} : Bool}
    hlt1
  Logic.false_true(hlt2)

def refute_holds_false_step(+m: Binding.ModelCode<Source.s0(),Candidate.U_false()>,
    +arr_eq: {Binding.arrow_at(Source.s0(),Candidate.U_false(),m,Source.e_head0()) == head0_arrow_of(False{}) :
      Arrow.Code<Candidate.U_false()>},
    +a: Z.Integer, +b: Z.Integer,
    eq0: {Some{Z.Nonnegative{0n}} == Some{a} : Maybe<&2,Z.Integer>},
    card_b: Collection.CardResult(Candidate.U_false(),Q0ImagePred(False{},m,Candidate.o0_false()),Some{b}),
    hlt: {Arith.lt_bool(a,b) == True{} : Bool}) -> Empty:
  match b:
    case Z.Negative{k}: card_b
    case Z.Nonnegative{n}:
      lt_zero_zero_absurd(a,n,
        Denotation.maybe_some_inj(Z.Integer,Z.Nonnegative{0n},a,eq0),
        Collection.has_card_eq_zero_of_empty(Candidate.U_false(),
          Q0ImagePred(False{},m,Candidate.o0_false()),n,card_b,
          y => img => image_false_empty(m,arr_eq,y,img)),
        hlt)

def refute_holds_false_unfold(+m: Binding.ModelCode<Source.s0(),Candidate.U_false()>,
    +he: {Binding.arrow_at(Source.s0(),Candidate.U_false(),m,Source.e_head0()) == head0_arrow_of(False{}) :
          Arrow.Code<Candidate.U_false()>},
    h: Denotation.Holds(Candidate.U_false(),Source.s0(),Candidate.integers_false(),m,[],
         Env.closed(Candidate.U_false(),Source.s0(),Candidate.o0_false()),Source.body0())) -> Empty:
  match h:
    case (+a,(+b,(eq0,(card_b,hlt)))):
      refute_holds_false_step(m,he,a,b,eq0,card_b,hlt)

def refute_holds_false(+m: Binding.ModelCode<Source.s0(),Candidate.U_false()>,
    +hv: {Binding.obj_at(Source.s0(),Candidate.U_false(),m,Source.v_sing()) ==
          Candidate.singleton_vcode(Candidate.U_false(),Candidate.o0_false()) : Vertex.Code<Candidate.U_false()>},
    +he: {Binding.arrow_at(Source.s0(),Candidate.U_false(),m,Source.e_head0()) == head0_arrow_of(False{}) :
          Arrow.Code<Candidate.U_false()>},
    holds: Predicate.ConstraintHolds(Candidate.U_false(),Source.constraint0(),
             Constraint.domains_nil(Source.s0()),Candidate.integers_false(),m)) -> Empty:
  hx: Vertex.Contains(Candidate.U_false(),Binding.obj_at(Source.s0(),Candidate.U_false(),m,Source.v_sing()),Candidate.o0_false()) =
    transport_contains(Candidate.U_false(),
      Candidate.singleton_vcode(Candidate.U_false(),Candidate.o0_false()),
      Binding.obj_at(Source.s0(),Candidate.U_false(),m,Source.v_sing()),
      Equal.sym(Vertex.Code<Candidate.U_false()>,
        Binding.obj_at(Source.s0(),Candidate.U_false(),m,Source.v_sing()),
        Candidate.singleton_vcode(Candidate.U_false(),Candidate.o0_false()),hv),
      Candidate.o0_false(),
      Structural.member_to_contains(Candidate.U_false(),
        Candidate.singleton_vcode(Candidate.U_false(),Candidate.o0_false()),
        Candidate.o0_false(),singleton_member(Candidate.U_false(),Candidate.o0_false())))
  refute_holds_false_unfold(m,he,holds(Candidate.o0_false(),hx))

# Witness 8 (0): config(False{}) violates SourceHolds.
# [proof->req~clafer-constraint-preservation~1]
def config_false_source_holds_rejected(
    sh: Bridge.ConfigSourceHolds(Source.ast(),Source.d_sing(),Source.hnodup(),Source.attachments(),
          Source.domains,Candidate.U_false(),Candidate.integers_false(),Candidate.config(False{}))) -> Empty:
  +m_role: Adm.RoleModelCode(Source.ast(),Source.d_sing(),Candidate.U_false()) =
    StructBridge.interpret_ast_code(Source.ast(),Source.d_sing(),Candidate.U_false(),Candidate.config(False{}))
  +ep: Adm.ModelEndpoints<Source.ast(),Source.d_sing(),Candidate.U_false(),m_role> =
    Adm.interpret_ast_endpoints(Source.ast(),Source.d_sing(),Candidate.U_false(),Candidate.config(False{}))
  +sm: Binding.ModelCode<Source.s0(),Candidate.U_false()> =
    Adm.support_model_code(Source.ast(),Source.d_sing(),Source.hnodup(),Source.attachments(),
      Candidate.U_false(),m_role,ep,Source.q0())
  refute_holds_false(sm,
    Adm.support_obj_eq_m(Source.ast(),Source.d_sing(),Source.hnodup(),Source.attachments(),
      Candidate.U_false(),m_role,ep,Source.q0(),Source.v_sing()),
    Adm.support_arrow_eq_m(Source.ast(),Source.d_sing(),Source.hnodup(),Source.attachments(),
      Candidate.U_false(),m_role,ep,Source.q0(),Source.e_head0()),
    sh(Source.q0()))

def refute_retained_false(
    ret: Predicate.RetainedMeaning<Candidate.U_false(),Source.constraint0(),
           Constraint.domains_nil(Source.s0()),Candidate.integers_false(),
           Graph.compose(Support.Vertex(Source.s0()),Support.Edge(Source.s0()),
             Occurrence.At(Source.ast()),Adm.RoleMapId(Source.ast(),Source.d_sing()),
             Vertex.Code<Candidate.U_false()>,Arrow.Code<Candidate.U_false()>,
             CompileBinding.binding_code(Source.ast(),Source.d_sing(),Source.hnodup(),Source.attachments(),Source.q0()),
             StructBridge.interpret_ast_code(Source.ast(),Source.d_sing(),Candidate.U_false(),Candidate.config(False{})))>) -> Empty:
  match ret:
    case Predicate.RetainedMeaning{m0,binding0,coherent0,holds0,(eq_v,eq_e)}:
      refute_holds_false(m0,eq_v(Source.v_sing()),eq_e(Source.e_head0()),holds0)

# Witness 9 (0): config(False{}) fails glued realized modelhood directly via
# Bridge.glued_descend_constraint_retain.
# [proof->req~clafer-constraint-preservation~1]
def config_false_glued_model_rejected(
    hm: Bridge.GluedModelFor(Source.ast(),Source.d_sing(),Source.hnodup(),Source.attachments(),
          Source.domains,Candidate.U_false(),Candidate.integers_false(),Candidate.config(False{}))) -> Empty:
  refute_retained_false(
    Bridge.glued_descend_constraint_retain(Source.ast(),Source.d_sing(),Source.hnodup(),Source.attachments(),
      Source.domains,Candidate.U_false(),Candidate.integers_false(),Candidate.config(False{}),Source.q0(),hm))

# Witness 10 (0): bad_int_config (empty d_int) is rejected by Admissible.
def lift_empty_int_absurd(
    lift: Vertex.LiftAt(Candidate.U_true(),
            R.domain(Candidate.U_true(),Candidate.integers_true()),
            Candidate.empty_vcode(Candidate.U_true()),
            Vertex.Box{Z.Nonnegative{0n}})) -> Empty:
  match lift:
    case (y,eq): Vertex.unbox(Empty,y)

def same_extent_empty_int_absurd(
    se: Vertex.SameExtent(Candidate.U_true(),
          Candidate.empty_vcode(Candidate.U_true()),
          R.domain(Candidate.U_true(),Candidate.integers_true()))) -> Empty:
  match se:
    case (forth,back): lift_empty_int_absurd(back(Vertex.Box{Z.Nonnegative{0n}}))

# [proof->req~clafer-constraint-preservation~1]
def bad_int_config_admissible_rejected(
    hadm: Adm.Admissible<Source.ast(),Source.d_sing(),Candidate.U_true(),Candidate.integers_true(),
            StructBridge.interpret_ast_code(Source.ast(),Source.d_sing(),Candidate.U_true(),Candidate.bad_int_config())>) -> Empty:
  same_extent_empty_int_absurd(
    Adm.admissible_integers(Source.ast(),Source.d_sing(),Candidate.U_true(),Candidate.integers_true(),
      StructBridge.interpret_ast_code(Source.ast(),Source.d_sing(),Candidate.U_true(),Candidate.bad_int_config()),
      hadm)(Source.d_int(),{==},Candidate.empty_vcode(Candidate.U_true()),{==}))

# ============================================================================
# Section 6: Single-Site Candidate Gate Hooks (Witness 11 & LAWS.bend)
# ============================================================================

# Holds unconditionally for BOTH Candidate.include_item() = True{} and False{}.
# [proof->req~clafer-constraint-preservation~1]
def selected_structural_and_admissible() -> StructuralAndAdmissible(Candidate.include_item()):
  config_structural_and_admissible(Candidate.include_item())
