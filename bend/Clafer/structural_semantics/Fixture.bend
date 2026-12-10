import Base
import ./Source.bend as Source
import ./Candidate.bend as Candidate
import ./Core.bend as Core
import ./Structural.bend as Structural
import ./AbstractMultiplicity.bend as AbstractMultiplicity
import ./Interpret.bend as Interpret
import ./Bridge.bend as Bridge
import ./Normalization.bend as Normalization
import ../mcs_family/Family.bend as Family
import ../mcs_family/Reference.bend as FamilyRef
import ../mcs_family/Shared.bend as Shared
import ../mcs_family/Occurrence.bend as FamOcc
import ../shape/Roles.bend as ShapeRoles
import ../shape/Slots.bend as Slots
import ../syntax/Data.bend as Syntax
import ../compile_local/Bank.bend as LocalBank
import ../../FormalCD/canonical_restrictions/Choice.bend as Choice
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Binding.bend as Binding
import ../../DPGraph/admitted/Pair.bend as Pair
import ../../DPGraph/admitted/Span.bend as Ends
import ../../DPGraph/interpretation/Packet.bend as Packet
import ../../DPGraph/isomorphism/Iso.bend as Iso
import ../../DPGraph/multiplicity/Batch.bend as Batch
import ../../DPGraph/multiplicity/BatchedIso.bend as BatchedIso
import ../../DPGraph/multiplicity/Embedding.bend as Embedding
import ../../DPGraph/multiplicity/Finite.bend as Finite
import ../../DPGraph/multiplicity/Range.bend as Range
import ../../DPGraph/navigation/FiniteOrder.bend as Order
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/span/Span.bend as Raw
import ../../DPGraph/support/Core.bend as Key

# Positive & negative witnesses for #375:
# 1. Polymorphic in +keep_disjoint: Typed, Admitted, LocalConditions, LocalIsModel, CompiledIsModel.
# 2. keep_disjoint == True{}: GlobalConditions, StructuralSatisfies, SatisfiesAST,
#    equal_erasure_satisfaction_to, AbstractMultiplicity.Holds, structural_reaches,
#    structural_rename_forward, and Normalization.normalize_satisfies.
# 3. keep_disjoint == False{}: CompiledIsModel holds, while DeclarationDisjoint,
#    StructuralSatisfies, and SatisfiesAST reject it (-> Empty).

# ============================================================================
# Section 1: Generic Empty / Singleton Vertex, Member, and Point-Iso Helpers
# ============================================================================

def box_unit() -> Vertex.Box<Unit>:
  Vertex.Box{Unit{}}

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
  Structural.with_member(A,Candidate.singleton_vcode(A,a),x,{a == x : A},mem,
    bx => owned => singleton_member_eq_box(A,a,x,bx,owned))

def empty_member_absurd(-A: Data, -R: Type, -x: A,
    mem: Structural.Member<A,Candidate.empty_vcode(A),x>) -> R:
  Structural.with_member(A,Candidate.empty_vcode(A),x,R,mem,
    bx => owned => Index.absurd(R,Vertex.unbox(Empty,bx)))

def contains_fiber_mem(-n: Nat, -U: Data, -s: Structural.Configuration<n,U>, -d: Index.At(n), -p: U,
    +w: Structural.ContainsFiber<n,U,s,d,p>) ->
    Structural.InContains(n,U,s,d,p,Structural.contains_fiber_obj(n,U,s,d,p,w)):
  match w:
    case Structural.ContainsFiber{obj,mem}: mem

def head_member_mem(-n: Nat, -U: Data, -s: Structural.Configuration<n,U>, -d: Index.At(n),
    +w: AbstractMultiplicity.HeadMember<n,U,s,d>) ->
    Structural.InHead(n,U,s,d,AbstractMultiplicity.head_member_obj(n,U,s,d,w)):
  match w:
    case AbstractMultiplicity.HeadMember{obj,mem}: mem

def child_fiber_decl(-n: Nat, -U: Data, -m: Core.Core<n>, -s: Structural.Configuration<n,U>,
    -d: Index.At(n), -p: U, w: Structural.ChildFiber<n,U,m,s,d,p>) -> Index.At(n):
  match w:
    case Structural.ChildFiber{cd,obj,is_c,mem}: cd

def child_fiber_is_child(-n: Nat, -U: Data, -m: Core.Core<n>, -s: Structural.Configuration<n,U>,
    -d: Index.At(n), -p: U, +w: Structural.ChildFiber<n,U,m,s,d,p>) ->
    {Core.row_parent(n,m,child_fiber_decl(n,U,m,s,d,p,w)) == Some{d} : Maybe<&2,Index.At(n)>}:
  match w:
    case Structural.ChildFiber{cd,obj,is_c,mem}: is_c

def child_fiber_mem(-n: Nat, -U: Data, -m: Core.Core<n>, -s: Structural.Configuration<n,U>,
    -d: Index.At(n), -p: U, +w: Structural.ChildFiber<n,U,m,s,d,p>) ->
    Structural.InContains(n,U,s,child_fiber_decl(n,U,m,s,d,p,w),p,
      Structural.child_fiber_obj(n,U,m,s,d,p,w)):
  match w:
    case Structural.ChildFiber{cd,obj,is_c,mem}: mem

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

def idx3_eq_absurd(+u1: Index.At(3n), +u2: Index.At(3n),
    hneq: {Core.idx_eq(3n,u1,u2) == False{} : Bool},
    eq: {u1 == u2 : Index.At(3n)}) -> Empty:
  Logic.false_true(Equal.trans(Bool,False{},Core.idx_eq(3n,u1,u2),True{},
    Equal.sym(Bool,Core.idx_eq(3n,u1,u2),False{},hneq),
    Core.idx_eq_complete(3n,u1,u2,eq)))

def idx6_eq_absurd(+d1: Index.At(6n), +d2: Index.At(6n),
    hneq: {Core.idx_eq(6n,d1,d2) == False{} : Bool},
    eq: {d1 == d2 : Index.At(6n)}) -> Empty:
  Logic.false_true(Equal.trans(Bool,False{},Core.idx_eq(6n,d1,d2),True{},
    Equal.sym(Bool,Core.idx_eq(6n,d1,d2),False{},hneq),
    Core.idx_eq_complete(6n,d1,d2,eq)))

# Point BatchedIso to Index.At(0n) (empty) and Index.At(1n) (singleton key).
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
    x1 => x2 => y1 => y2 => same => r1 => r2 => Index.absurd(
      Key.Same(H,I,fi,x1,x2),y1)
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

# ============================================================================
# Section 2: Polymorphic Candidate Proofs (+keep_disjoint: Bool)
# ============================================================================

def extra_head_valid(+keep_disjoint: Bool) ->
    Vertex.Valid(Index.At(3n),Candidate.extra_head(keep_disjoint)):
  match keep_disjoint:
    case True{}: empty_vertex_valid(Index.At(3n))
    case False{}: singleton_vertex_valid(Index.At(3n),Candidate.o_book())

def admitted_at(+keep_disjoint: Bool, +d: Index.At(6n)) ->
    Vertex.Valid(Index.At(3n),Structural.head_at(6n,Index.At(3n),Candidate.config(keep_disjoint),d)):
  match d:
    case Index.ZeroIndex{}: singleton_vertex_valid(Index.At(3n),Candidate.o_root())
    case Index.NextIndex{Index.ZeroIndex{}}: singleton_vertex_valid(Index.At(3n),Candidate.o_book())
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}: singleton_vertex_valid(Index.At(3n),Candidate.o_chap())
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}: extra_head_valid(keep_disjoint)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}:
      singleton_vertex_valid(Index.At(3n),Candidate.o_book())
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}:
      empty_vertex_valid(Index.At(3n))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}}:
      Index.absurd(Vertex.Valid(Index.At(3n),Structural.head_at(6n,Index.At(3n),Candidate.config(keep_disjoint),
        Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}})),emp)

def admitted(+keep_disjoint: Bool) -> Structural.Admitted(6n,Index.At(3n),Candidate.config(keep_disjoint)):
  d => admitted_at(keep_disjoint,d)

def admitted_copies(+k: Nat, +keep_disjoint: Bool) ->
    Structural.Copies(k,Structural.Admitted(6n,Index.At(3n),Candidate.config(keep_disjoint))):
  match k:
    case 0n: Unit{}
    case 1n+p: (admitted(keep_disjoint),admitted_copies(p,keep_disjoint))

def cast_in_head(+keep_disjoint: Bool, +d: Index.At(6n), -u1: Index.At(3n), -u2: Index.At(3n),
    eq: {u1 == u2 : Index.At(3n)},
    mem: Structural.InHead(6n,Index.At(3n),Candidate.config(keep_disjoint),d,u1)) ->
    Structural.InHead(6n,Index.At(3n),Candidate.config(keep_disjoint),d,u2):
  %eq : Structural.InHead(6n,Index.At(3n),Candidate.config(keep_disjoint),d,_)
  mem

def contains_typed_c3(+keep_disjoint: Bool, +p: Index.At(3n), +x: Index.At(3n),
    mem: Structural.InContains(6n,Index.At(3n),Candidate.config(keep_disjoint),Source.c3(),p,x)) ->
    (Structural.InHead(6n,Index.At(3n),Candidate.config(keep_disjoint),Source.c3(),x) &
     (&c: Index.At(6n) ->
       ({Core.row_parent(6n,Source.core(),Source.c3()) == Some{c} : Maybe<&2,Index.At(6n)>} &
        Structural.InHead(6n,Index.At(3n),Candidate.config(keep_disjoint),c,p)))):
  match keep_disjoint:
    case True{}:
      empty_member_absurd(Pair.LinkPair<Index.At(3n),Index.At(3n)>,
        Structural.InHead(6n,Index.At(3n),Candidate.config(True{}),Source.c3(),x) &
          (&c: Index.At(6n) ->
            ({Core.row_parent(6n,Source.core(),Source.c3()) == Some{c} : Maybe<&2,Index.At(6n)>} &
             Structural.InHead(6n,Index.At(3n),Candidate.config(True{}),c,p))),
        Pair.LinkPair{p,x},mem)
    case False{}:
      Normalization.with_pair_type(
        {Candidate.o_book() == p : Index.At(3n)},
        {Candidate.o_book() == x : Index.At(3n)},
        (Structural.InHead(6n,Index.At(3n),Candidate.config(False{}),Source.c3(),x) &
         (&c: Index.At(6n) ->
           ({Core.row_parent(6n,Source.core(),Source.c3()) == Some{c} : Maybe<&2,Index.At(6n)>} &
            Structural.InHead(6n,Index.At(3n),Candidate.config(False{}),c,p)))),
        singleton_pair_member_eqs(Index.At(3n),Index.At(3n),Candidate.o_book(),Candidate.o_book(),p,x,mem),
        ep => ex =>
          (cast_in_head(False{},Source.c3(),Candidate.o_book(),x,ex,
             singleton_member(Index.At(3n),Candidate.o_book())),
           (Source.c1(),({==},
             cast_in_head(False{},Source.c1(),Candidate.o_book(),p,ep,
               singleton_member(Index.At(3n),Candidate.o_book()))))))

def contains_typed_at(+keep_disjoint: Bool, +d: Index.At(6n), +p: Index.At(3n), +x: Index.At(3n),
    mem: Structural.InContains(6n,Index.At(3n),Candidate.config(keep_disjoint),d,p,x)) ->
    (Structural.InHead(6n,Index.At(3n),Candidate.config(keep_disjoint),d,x) &
     (&c: Index.At(6n) ->
       ({Core.row_parent(6n,Source.core(),d) == Some{c} : Maybe<&2,Index.At(6n)>} &
        Structural.InHead(6n,Index.At(3n),Candidate.config(keep_disjoint),c,p)))):
  match d:
    case Index.ZeroIndex{}:
      empty_member_absurd(Pair.LinkPair<Index.At(3n),Index.At(3n)>,
        Structural.InHead(6n,Index.At(3n),Candidate.config(keep_disjoint),Source.c0(),x) &
          (&c: Index.At(6n) -> ({Core.row_parent(6n,Source.core(),Source.c0()) == Some{c} : Maybe<&2,Index.At(6n)>} &
            Structural.InHead(6n,Index.At(3n),Candidate.config(keep_disjoint),c,p))),
        Pair.LinkPair{p,x},mem)
    case Index.NextIndex{Index.ZeroIndex{}}:
      Normalization.with_pair_type(
        {Candidate.o_root() == p : Index.At(3n)},
        {Candidate.o_book() == x : Index.At(3n)},
        (Structural.InHead(6n,Index.At(3n),Candidate.config(keep_disjoint),Source.c1(),x) &
         (&c: Index.At(6n) -> ({Core.row_parent(6n,Source.core(),Source.c1()) == Some{c} : Maybe<&2,Index.At(6n)>} &
           Structural.InHead(6n,Index.At(3n),Candidate.config(keep_disjoint),c,p)))),
        singleton_pair_member_eqs(Index.At(3n),Index.At(3n),Candidate.o_root(),Candidate.o_book(),p,x,mem),
        ep => ex =>
          (cast_in_head(keep_disjoint,Source.c1(),Candidate.o_book(),x,ex,
             singleton_member(Index.At(3n),Candidate.o_book())),
           (Source.c0(),({==},
             cast_in_head(keep_disjoint,Source.c0(),Candidate.o_root(),p,ep,
               singleton_member(Index.At(3n),Candidate.o_root()))))))
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      Normalization.with_pair_type(
        {Candidate.o_book() == p : Index.At(3n)},
        {Candidate.o_chap() == x : Index.At(3n)},
        (Structural.InHead(6n,Index.At(3n),Candidate.config(keep_disjoint),Source.c2(),x) &
         (&c: Index.At(6n) -> ({Core.row_parent(6n,Source.core(),Source.c2()) == Some{c} : Maybe<&2,Index.At(6n)>} &
           Structural.InHead(6n,Index.At(3n),Candidate.config(keep_disjoint),c,p)))),
        singleton_pair_member_eqs(Index.At(3n),Index.At(3n),Candidate.o_book(),Candidate.o_chap(),p,x,mem),
        ep => ex =>
          (cast_in_head(keep_disjoint,Source.c2(),Candidate.o_chap(),x,ex,
             singleton_member(Index.At(3n),Candidate.o_chap())),
           (Source.c1(),({==},
             cast_in_head(keep_disjoint,Source.c1(),Candidate.o_book(),p,ep,
               singleton_member(Index.At(3n),Candidate.o_book()))))))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      contains_typed_c3(keep_disjoint,p,x,mem)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}:
      empty_member_absurd(Pair.LinkPair<Index.At(3n),Index.At(3n)>,
        Structural.InHead(6n,Index.At(3n),Candidate.config(keep_disjoint),Source.c4(),x) &
          (&c: Index.At(6n) -> ({Core.row_parent(6n,Source.core(),Source.c4()) == Some{c} : Maybe<&2,Index.At(6n)>} &
            Structural.InHead(6n,Index.At(3n),Candidate.config(keep_disjoint),c,p))),
        Pair.LinkPair{p,x},mem)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}:
      empty_member_absurd(Pair.LinkPair<Index.At(3n),Index.At(3n)>,
        Structural.InHead(6n,Index.At(3n),Candidate.config(keep_disjoint),Source.c5(),x) &
          (&c: Index.At(6n) -> ({Core.row_parent(6n,Source.core(),Source.c5()) == Some{c} : Maybe<&2,Index.At(6n)>} &
            Structural.InHead(6n,Index.At(3n),Candidate.config(keep_disjoint),c,p))),
        Pair.LinkPair{p,x},mem)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}}:
      Index.absurd(
        Structural.InHead(6n,Index.At(3n),Candidate.config(keep_disjoint),
          Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}},x) &
          (&c: Index.At(6n) -> ({Core.row_parent(6n,Source.core(),
            Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}}) == Some{c} : Maybe<&2,Index.At(6n)>} &
            Structural.InHead(6n,Index.At(3n),Candidate.config(keep_disjoint),c,p))),
        emp)

def deref_typed_at(+keep_disjoint: Bool, +d: Index.At(6n), +x: Index.At(3n), +t: Index.At(3n),
    mem: Structural.InDeref(6n,Index.At(3n),Candidate.config(keep_disjoint),d,x,t)) ->
    (Structural.InHead(6n,Index.At(3n),Candidate.config(keep_disjoint),d,x) &
     (&c: Index.At(6n) ->
       ({Core.row_target(6n,Source.core(),d) == Some{c} : Maybe<&2,Index.At(6n)>} &
        Structural.InHead(6n,Index.At(3n),Candidate.config(keep_disjoint),c,t)))):
  match d:
    case Index.ZeroIndex{}:
      empty_member_absurd(Pair.LinkPair<Index.At(3n),Index.At(3n)>,
        Structural.InHead(6n,Index.At(3n),Candidate.config(keep_disjoint),Source.c0(),x) &
          (&c: Index.At(6n) -> ({Core.row_target(6n,Source.core(),Source.c0()) == Some{c} : Maybe<&2,Index.At(6n)>} &
            Structural.InHead(6n,Index.At(3n),Candidate.config(keep_disjoint),c,t))),
        Pair.LinkPair{x,t},mem)
    case Index.NextIndex{Index.ZeroIndex{}}:
      empty_member_absurd(Pair.LinkPair<Index.At(3n),Index.At(3n)>,
        Structural.InHead(6n,Index.At(3n),Candidate.config(keep_disjoint),Source.c1(),x) &
          (&c: Index.At(6n) -> ({Core.row_target(6n,Source.core(),Source.c1()) == Some{c} : Maybe<&2,Index.At(6n)>} &
            Structural.InHead(6n,Index.At(3n),Candidate.config(keep_disjoint),c,t))),
        Pair.LinkPair{x,t},mem)
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      Normalization.with_pair_type(
        {Candidate.o_chap() == x : Index.At(3n)},
        {Candidate.o_book() == t : Index.At(3n)},
        (Structural.InHead(6n,Index.At(3n),Candidate.config(keep_disjoint),Source.c2(),x) &
         (&c: Index.At(6n) -> ({Core.row_target(6n,Source.core(),Source.c2()) == Some{c} : Maybe<&2,Index.At(6n)>} &
           Structural.InHead(6n,Index.At(3n),Candidate.config(keep_disjoint),c,t)))),
        singleton_pair_member_eqs(Index.At(3n),Index.At(3n),Candidate.o_chap(),Candidate.o_book(),x,t,mem),
        ex => et =>
          (cast_in_head(keep_disjoint,Source.c2(),Candidate.o_chap(),x,ex,
             singleton_member(Index.At(3n),Candidate.o_chap())),
           (Source.c1(),({==},
             cast_in_head(keep_disjoint,Source.c1(),Candidate.o_book(),t,et,
               singleton_member(Index.At(3n),Candidate.o_book()))))))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      empty_member_absurd(Pair.LinkPair<Index.At(3n),Index.At(3n)>,
        Structural.InHead(6n,Index.At(3n),Candidate.config(keep_disjoint),Source.c3(),x) &
          (&c: Index.At(6n) -> ({Core.row_target(6n,Source.core(),Source.c3()) == Some{c} : Maybe<&2,Index.At(6n)>} &
            Structural.InHead(6n,Index.At(3n),Candidate.config(keep_disjoint),c,t))),
        Pair.LinkPair{x,t},mem)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}:
      empty_member_absurd(Pair.LinkPair<Index.At(3n),Index.At(3n)>,
        Structural.InHead(6n,Index.At(3n),Candidate.config(keep_disjoint),Source.c4(),x) &
          (&c: Index.At(6n) -> ({Core.row_target(6n,Source.core(),Source.c4()) == Some{c} : Maybe<&2,Index.At(6n)>} &
            Structural.InHead(6n,Index.At(3n),Candidate.config(keep_disjoint),c,t))),
        Pair.LinkPair{x,t},mem)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}:
      empty_member_absurd(Pair.LinkPair<Index.At(3n),Index.At(3n)>,
        Structural.InHead(6n,Index.At(3n),Candidate.config(keep_disjoint),Source.c5(),x) &
          (&c: Index.At(6n) -> ({Core.row_target(6n,Source.core(),Source.c5()) == Some{c} : Maybe<&2,Index.At(6n)>} &
            Structural.InHead(6n,Index.At(3n),Candidate.config(keep_disjoint),c,t))),
        Pair.LinkPair{x,t},mem)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}}:
      Index.absurd(
        Structural.InHead(6n,Index.At(3n),Candidate.config(keep_disjoint),
          Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}},x) &
          (&c: Index.At(6n) -> ({Core.row_target(6n,Source.core(),
            Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}}) == Some{c} : Maybe<&2,Index.At(6n)>} &
            Structural.InHead(6n,Index.At(3n),Candidate.config(keep_disjoint),c,t))),
        emp)

def typed(+keep_disjoint: Bool) -> Structural.Typed(6n,Index.At(3n),Source.core(),Candidate.config(keep_disjoint)):
  (d => p => x => mem => contains_typed_at(keep_disjoint,d,p,x,mem),
   d => x => t => mem => deref_typed_at(keep_disjoint,d,x,t,mem))

def typed_copies(+k: Nat, +keep_disjoint: Bool) ->
    Structural.Copies(k,Structural.Typed(6n,Index.At(3n),Source.core(),Candidate.config(keep_disjoint))):
  match k:
    case 0n: Unit{}
    case 1n+p: (typed(keep_disjoint),typed_copies(p,keep_disjoint))

def cfib_in_head(+keep_disjoint: Bool, +d: Index.At(6n), +pu: Index.At(3n),
    +y: Structural.ContainsFiber<6n,Index.At(3n),Candidate.config(keep_disjoint),d,pu>) ->
    Structural.InHead(6n,Index.At(3n),Candidate.config(keep_disjoint),d,
      Structural.contains_fiber_obj(6n,Index.At(3n),Candidate.config(keep_disjoint),d,pu,y)):
  +xu: Index.At(3n) = Structural.contains_fiber_obj(6n,Index.At(3n),Candidate.config(keep_disjoint),d,pu,y)
  Normalization.with_pair_type(
    Structural.InHead(6n,Index.At(3n),Candidate.config(keep_disjoint),d,xu),
    &c: Index.At(6n) -> ({Core.row_parent(6n,Source.core(),d) == Some{c} : Maybe<&2,Index.At(6n)>} &
      Structural.InHead(6n,Index.At(3n),Candidate.config(keep_disjoint),c,pu)),
    Structural.InHead(6n,Index.At(3n),Candidate.config(keep_disjoint),d,xu),
    contains_typed_at(keep_disjoint,d,pu,xu,
      contains_fiber_mem(6n,Index.At(3n),Candidate.config(keep_disjoint),d,pu,y)),
    hx => par => hx)

def contains_heads_vec(+keep_disjoint: Bool, +d: Index.At(6n), +pu: Index.At(3n), +len: Nat,
    +ys: Finite.Vec(Structural.ContainsFiber<6n,Index.At(3n),Candidate.config(keep_disjoint),d,pu>,len)) ->
    Interpret.ContainsHeadsVec(6n,Index.At(3n),Candidate.config(keep_disjoint),d,pu,len,ys):
  match len:
    case 0n: Unit{}
    case 1n+p:
      match ys:
        case Finite.Cell{y,yt}:
          Finite.Cell{cfib_in_head(keep_disjoint,d,pu,y),contains_heads_vec(keep_disjoint,d,pu,p,yt)}

def batch_contains_heads(+keep_disjoint: Bool) ->
    Interpret.BatchContainsHeads(6n,Index.At(3n),Candidate.config(keep_disjoint)):
  d => pu => len => ys => contains_heads_vec(keep_disjoint,d,pu,len,ys)

def c2_deref_step(+keep_disjoint: Bool, +x: Index.At(3n),
    hx: Structural.InHead(6n,Index.At(3n),Candidate.config(keep_disjoint),Source.c2(),x)) ->
    Interpret.DerefStep<6n,Index.At(3n),Source.core(),Candidate.config(keep_disjoint),Source.c2(),x>:
  Interpret.DerefStep{
    Candidate.o_book(),
    (%singleton_member_eq(Index.At(3n),Candidate.o_chap(),x,hx) :
       Structural.Member<Pair.LinkPair<Index.At(3n),Index.At(3n)>,
         Candidate.singleton_pair(Candidate.o_chap(),Candidate.o_book()),Pair.LinkPair{_,Candidate.o_book()}>
     singleton_member(Pair.LinkPair<Index.At(3n),Index.At(3n)>,Pair.LinkPair{Candidate.o_chap(),Candidate.o_book()})),
    singleton_member(Index.At(3n),Candidate.o_book())
  }

def c2_deref_steps_vec(+keep_disjoint: Bool, +len: Nat, +xs: Finite.Vec(Index.At(3n),len),
    hxs: Interpret.HeadMembersVec(6n,Index.At(3n),Candidate.config(keep_disjoint),Source.c2(),len,xs)) ->
    Interpret.DerefStepsVec(6n,Index.At(3n),Source.core(),Candidate.config(keep_disjoint),Source.c2(),len,xs):
  match len:
    case 0n: Unit{}
    case 1n+p:
      match xs:
        case Finite.Cell{x,xt}:
          match hxs:
            case Finite.Cell{hx,hxt}:
              Finite.Cell{c2_deref_step(keep_disjoint,x,hx),c2_deref_steps_vec(keep_disjoint,p,xt,hxt)}

def batch_deref_targets_at(+keep_disjoint: Bool, +d: Index.At(6n), +t: Index.At(6n),
    htgt: {Core.row_target(6n,Source.core(),d) == Some{t} : Maybe<&2,Index.At(6n)>},
    +len: Nat, +xs: Finite.Vec(Index.At(3n),len),
    hxs: Interpret.HeadMembersVec(6n,Index.At(3n),Candidate.config(keep_disjoint),d,len,xs)) ->
    Interpret.DerefStepsVec(6n,Index.At(3n),Source.core(),Candidate.config(keep_disjoint),d,len,xs):
  match d:
    case Index.ZeroIndex{}:
      Index.absurd(Interpret.DerefStepsVec(6n,Index.At(3n),Source.core(),Candidate.config(keep_disjoint),Source.c0(),len,xs),Bridge.none_some_empty(Index.At(6n),t,htgt))
    case Index.NextIndex{Index.ZeroIndex{}}:
      Index.absurd(Interpret.DerefStepsVec(6n,Index.At(3n),Source.core(),Candidate.config(keep_disjoint),Source.c1(),len,xs),Bridge.none_some_empty(Index.At(6n),t,htgt))
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      c2_deref_steps_vec(keep_disjoint,len,xs,hxs)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      Index.absurd(Interpret.DerefStepsVec(6n,Index.At(3n),Source.core(),Candidate.config(keep_disjoint),Source.c3(),len,xs),Bridge.none_some_empty(Index.At(6n),t,htgt))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}:
      Index.absurd(Interpret.DerefStepsVec(6n,Index.At(3n),Source.core(),Candidate.config(keep_disjoint),Source.c4(),len,xs),Bridge.none_some_empty(Index.At(6n),t,htgt))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}:
      Index.absurd(Interpret.DerefStepsVec(6n,Index.At(3n),Source.core(),Candidate.config(keep_disjoint),Source.c5(),len,xs),Bridge.none_some_empty(Index.At(6n),t,htgt))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}}:
      Index.absurd(Interpret.DerefStepsVec(6n,Index.At(3n),Source.core(),Candidate.config(keep_disjoint),
        Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}},len,xs),emp)

def batch_deref_targets(+keep_disjoint: Bool) ->
    Interpret.BatchDerefTargets(6n,Index.At(3n),Source.core(),Candidate.config(keep_disjoint)):
  d => t => htgt => len => xs => hxs => batch_deref_targets_at(keep_disjoint,d,t,htgt,len,xs,hxs)

# LocalConditions(keep_disjoint): Inherits, Parents, References, Keys, Multiplicities.
def inherits_at(+keep_disjoint: Bool, +d: Index.At(6n), +c: Index.At(6n),
    hsup: {Core.row_super(6n,Source.core(),d) == Some{c} : Maybe<&2,Index.At(6n)>},
    +x: Index.At(3n), hx: Structural.InHead(6n,Index.At(3n),Candidate.config(keep_disjoint),d,x)) ->
    Structural.InHead(6n,Index.At(3n),Candidate.config(keep_disjoint),c,x):
  match d:
    case Index.ZeroIndex{}:
      Index.absurd(Structural.InHead(6n,Index.At(3n),Candidate.config(keep_disjoint),c,x),Bridge.none_some_empty(Index.At(6n),c,hsup))
    case Index.NextIndex{Index.ZeroIndex{}}:
      (%Equal.cong(Maybe<&2,Index.At(6n)>,Index.At(6n),o => FamilyRef.get(Index.At(6n),o,Source.c4()),Some{Source.c4()},Some{c},hsup) :
         Structural.InHead(6n,Index.At(3n),Candidate.config(keep_disjoint),_,x)
       cast_in_head(keep_disjoint,Source.c4(),Candidate.o_book(),x,
         singleton_member_eq(Index.At(3n),Candidate.o_book(),x,hx),
         singleton_member(Index.At(3n),Candidate.o_book())))
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      Index.absurd(Structural.InHead(6n,Index.At(3n),Candidate.config(keep_disjoint),c,x),Bridge.none_some_empty(Index.At(6n),c,hsup))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      Index.absurd(Structural.InHead(6n,Index.At(3n),Candidate.config(keep_disjoint),c,x),Bridge.none_some_empty(Index.At(6n),c,hsup))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}:
      Index.absurd(Structural.InHead(6n,Index.At(3n),Candidate.config(keep_disjoint),c,x),Bridge.none_some_empty(Index.At(6n),c,hsup))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}:
      Index.absurd(Structural.InHead(6n,Index.At(3n),Candidate.config(keep_disjoint),c,x),Bridge.none_some_empty(Index.At(6n),c,hsup))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}}:
      Index.absurd(Structural.InHead(6n,Index.At(3n),Candidate.config(keep_disjoint),c,x),emp)

def inherits(+keep_disjoint: Bool) -> Structural.Inherits(6n,Index.At(3n),Source.core(),Candidate.config(keep_disjoint)):
  d => c => hsup => x => hx => inherits_at(keep_disjoint,d,c,hsup,x,hx)

def unique_singleton_rel(+p0: Index.At(3n), +x0: Index.At(3n), +x: Index.At(3n),
    ex: {x0 == x : Index.At(3n)}) ->
    (&p: Index.At(3n) ->
      (Structural.Member<Pair.LinkPair<Index.At(3n),Index.At(3n)>,Candidate.singleton_pair(p0,x0),Pair.LinkPair{p,x}> &
       (@+p1: Index.At(3n) -> @+p2: Index.At(3n) ->
        Structural.Member<Pair.LinkPair<Index.At(3n),Index.At(3n)>,Candidate.singleton_pair(p0,x0),Pair.LinkPair{p1,x}> ->
        Structural.Member<Pair.LinkPair<Index.At(3n),Index.At(3n)>,Candidate.singleton_pair(p0,x0),Pair.LinkPair{p2,x}> ->
        {p1 == p2 : Index.At(3n)}))):
  (p0,
   ((%ex : Structural.Member<Pair.LinkPair<Index.At(3n),Index.At(3n)>,Candidate.singleton_pair(p0,x0),Pair.LinkPair{p0,_}>
     singleton_member(Pair.LinkPair<Index.At(3n),Index.At(3n)>,Pair.LinkPair{p0,x0})),
    p1 => p2 => m1 => m2 =>
      Equal.trans(Index.At(3n),p1,p0,p2,
        Equal.sym(Index.At(3n),p0,p1,pair_eq_left(Index.At(3n),Index.At(3n),p0,x0,p1,x,
          singleton_member_eq(Pair.LinkPair<Index.At(3n),Index.At(3n)>,Pair.LinkPair{p0,x0},Pair.LinkPair{p1,x},m1))),
        pair_eq_left(Index.At(3n),Index.At(3n),p0,x0,p2,x,
          singleton_member_eq(Pair.LinkPair<Index.At(3n),Index.At(3n)>,Pair.LinkPair{p0,x0},Pair.LinkPair{p2,x},m2)))))

def parents_c3(+keep_disjoint: Bool, +x: Index.At(3n),
    hx: Structural.InHead(6n,Index.At(3n),Candidate.config(keep_disjoint),Source.c3(),x)) ->
    Structural.UniqueParent(6n,Index.At(3n),Candidate.config(keep_disjoint),Source.c3(),x):
  match keep_disjoint:
    case True{}:
      empty_member_absurd(Index.At(3n),
        Structural.UniqueParent(6n,Index.At(3n),Candidate.config(True{}),Source.c3(),x),x,hx)
    case False{}:
      unique_singleton_rel(Candidate.o_book(),Candidate.o_book(),x,
        singleton_member_eq(Index.At(3n),Candidate.o_book(),x,hx))

def parents_at(+keep_disjoint: Bool, +d: Index.At(6n), +c: Index.At(6n),
    hpar: {Core.row_parent(6n,Source.core(),d) == Some{c} : Maybe<&2,Index.At(6n)>},
    +x: Index.At(3n), hx: Structural.InHead(6n,Index.At(3n),Candidate.config(keep_disjoint),d,x)) ->
    Structural.UniqueParent(6n,Index.At(3n),Candidate.config(keep_disjoint),d,x):
  match d:
    case Index.ZeroIndex{}:
      Index.absurd(Structural.UniqueParent(6n,Index.At(3n),Candidate.config(keep_disjoint),Source.c0(),x),Bridge.none_some_empty(Index.At(6n),c,hpar))
    case Index.NextIndex{Index.ZeroIndex{}}:
      unique_singleton_rel(Candidate.o_root(),Candidate.o_book(),x,singleton_member_eq(Index.At(3n),Candidate.o_book(),x,hx))
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      unique_singleton_rel(Candidate.o_book(),Candidate.o_chap(),x,singleton_member_eq(Index.At(3n),Candidate.o_chap(),x,hx))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      parents_c3(keep_disjoint,x,hx)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}:
      Index.absurd(Structural.UniqueParent(6n,Index.At(3n),Candidate.config(keep_disjoint),Source.c4(),x),Bridge.none_some_empty(Index.At(6n),c,hpar))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}:
      Index.absurd(Structural.UniqueParent(6n,Index.At(3n),Candidate.config(keep_disjoint),Source.c5(),x),Bridge.none_some_empty(Index.At(6n),c,hpar))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}}:
      Index.absurd(Structural.UniqueParent(6n,Index.At(3n),Candidate.config(keep_disjoint),
        Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}},x),emp)

def parents(+keep_disjoint: Bool) -> Structural.Parents(6n,Index.At(3n),Source.core(),Candidate.config(keep_disjoint)):
  d => c => hpar => x => hx => parents_at(keep_disjoint,d,c,hpar,x,hx)

def unique_deref_c2(+keep_disjoint: Bool, +x: Index.At(3n),
    ex: {Candidate.o_chap() == x : Index.At(3n)}) ->
    Structural.UniqueDeref(6n,Index.At(3n),Candidate.config(keep_disjoint),Source.c2(),x):
  (Candidate.o_book(),
   ((%ex : Structural.Member<Pair.LinkPair<Index.At(3n),Index.At(3n)>,
       Candidate.singleton_pair(Candidate.o_chap(),Candidate.o_book()),Pair.LinkPair{_,Candidate.o_book()}>
     singleton_member(Pair.LinkPair<Index.At(3n),Index.At(3n)>,Pair.LinkPair{Candidate.o_chap(),Candidate.o_book()})),
    t1 => t2 => m1 => m2 =>
      Equal.trans(Index.At(3n),t1,Candidate.o_book(),t2,
        Equal.sym(Index.At(3n),Candidate.o_book(),t1,pair_eq_right(Index.At(3n),Index.At(3n),Candidate.o_chap(),Candidate.o_book(),x,t1,
          singleton_member_eq(Pair.LinkPair<Index.At(3n),Index.At(3n)>,Pair.LinkPair{Candidate.o_chap(),Candidate.o_book()},Pair.LinkPair{x,t1},m1))),
        pair_eq_right(Index.At(3n),Index.At(3n),Candidate.o_chap(),Candidate.o_book(),x,t2,
          singleton_member_eq(Pair.LinkPair<Index.At(3n),Index.At(3n)>,Pair.LinkPair{Candidate.o_chap(),Candidate.o_book()},Pair.LinkPair{x,t2},m2)))))

def references_at(+keep_disjoint: Bool, +d: Index.At(6n), +c: Index.At(6n),
    htgt: {Core.row_target(6n,Source.core(),d) == Some{c} : Maybe<&2,Index.At(6n)>},
    +x: Index.At(3n), hx: Structural.InHead(6n,Index.At(3n),Candidate.config(keep_disjoint),d,x)) ->
    Structural.UniqueDeref(6n,Index.At(3n),Candidate.config(keep_disjoint),d,x):
  match d:
    case Index.ZeroIndex{}:
      Index.absurd(Structural.UniqueDeref(6n,Index.At(3n),Candidate.config(keep_disjoint),Source.c0(),x),Bridge.none_some_empty(Index.At(6n),c,htgt))
    case Index.NextIndex{Index.ZeroIndex{}}:
      Index.absurd(Structural.UniqueDeref(6n,Index.At(3n),Candidate.config(keep_disjoint),Source.c1(),x),Bridge.none_some_empty(Index.At(6n),c,htgt))
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      unique_deref_c2(keep_disjoint,x,singleton_member_eq(Index.At(3n),Candidate.o_chap(),x,hx))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      Index.absurd(Structural.UniqueDeref(6n,Index.At(3n),Candidate.config(keep_disjoint),Source.c3(),x),Bridge.none_some_empty(Index.At(6n),c,htgt))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}:
      Index.absurd(Structural.UniqueDeref(6n,Index.At(3n),Candidate.config(keep_disjoint),Source.c4(),x),Bridge.none_some_empty(Index.At(6n),c,htgt))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}:
      Index.absurd(Structural.UniqueDeref(6n,Index.At(3n),Candidate.config(keep_disjoint),Source.c5(),x),Bridge.none_some_empty(Index.At(6n),c,htgt))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}}:
      Index.absurd(Structural.UniqueDeref(6n,Index.At(3n),Candidate.config(keep_disjoint),
        Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}},x),emp)

def references(+keep_disjoint: Bool) -> Structural.References(6n,Index.At(3n),Source.core(),Candidate.config(keep_disjoint)):
  d => c => htgt => x => hx => references_at(keep_disjoint,d,c,htgt,x,hx)

def basic_not_refset(-R: Type,
    hk: {Syntax.Basic{} == Syntax.ReferenceSet{} : Syntax.DeclKind}) -> R:
  Index.absurd(R,Logic.false_true(Equal.cong(Syntax.DeclKind,Bool,ShapeRoles.reference,
    Syntax.Basic{},Syntax.ReferenceSet{},hk)))

def keys_at(+keep_disjoint: Bool, +d: Index.At(6n),
    hk: {FamilyRef.kind(Index.At(6n),Core.row_ref(6n,Source.core(),d)) == Syntax.ReferenceSet{} : Syntax.DeclKind},
    +x: Index.At(3n), +y: Index.At(3n),
    ant: Structural.KeyAntecedent(6n,Index.At(3n),Candidate.config(keep_disjoint),d,x,y)) ->
    {x == y : Index.At(3n)}:
  match d:
    case Index.ZeroIndex{}: basic_not_refset({x == y : Index.At(3n)},hk)
    case Index.NextIndex{Index.ZeroIndex{}}: basic_not_refset({x == y : Index.At(3n)},hk)
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      match ant:
        case (hx,(hy,sel)):
          Equal.trans(Index.At(3n),x,Candidate.o_chap(),y,
            Equal.sym(Index.At(3n),Candidate.o_chap(),x,singleton_member_eq(Index.At(3n),Candidate.o_chap(),x,hx)),
            singleton_member_eq(Index.At(3n),Candidate.o_chap(),y,hy))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}: basic_not_refset({x == y : Index.At(3n)},hk)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}: basic_not_refset({x == y : Index.At(3n)},hk)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}: basic_not_refset({x == y : Index.At(3n)},hk)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}}:
      Index.absurd({x == y : Index.At(3n)},emp)

def keys(+keep_disjoint: Bool) -> Structural.Keys(6n,Index.At(3n),Source.core(),Candidate.config(keep_disjoint)):
  d => hk => x => y => ant => keys_at(keep_disjoint,d,hk,x,y,ant)

def cfib_singleton_obj(+keep_disjoint: Bool, +d: Index.At(6n), +p0: Index.At(3n), +x0: Index.At(3n), +p: Index.At(3n),
    hrel: {Structural.contains_at(6n,Index.At(3n),Candidate.config(keep_disjoint),d) == Candidate.singleton_pair(p0,x0) : Vertex.Code<Pair.LinkPair<Index.At(3n),Index.At(3n)>>},
    +w: Structural.ContainsFiber<6n,Index.At(3n),Candidate.config(keep_disjoint),d,p>) ->
    {x0 == Structural.contains_fiber_obj(6n,Index.At(3n),Candidate.config(keep_disjoint),d,p,w) : Index.At(3n)}:
  +obj: Index.At(3n) = Structural.contains_fiber_obj(6n,Index.At(3n),Candidate.config(keep_disjoint),d,p,w)
  pair_eq_right(Index.At(3n),Index.At(3n),p0,x0,p,obj,
    singleton_member_eq(Pair.LinkPair<Index.At(3n),Index.At(3n)>,Pair.LinkPair{p0,x0},Pair.LinkPair{p,obj},
      (%hrel : Structural.Member<Pair.LinkPair<Index.At(3n),Index.At(3n)>,_,Pair.LinkPair{p,obj}>
       contains_fiber_mem(6n,Index.At(3n),Candidate.config(keep_disjoint),d,p,w))))

def cfib_empty_absurd(+keep_disjoint: Bool, +d: Index.At(6n), +p: Index.At(3n),
    hrel: {Structural.contains_at(6n,Index.At(3n),Candidate.config(keep_disjoint),d) == Candidate.empty_pair() : Vertex.Code<Pair.LinkPair<Index.At(3n),Index.At(3n)>>},
    +w: Structural.ContainsFiber<6n,Index.At(3n),Candidate.config(keep_disjoint),d,p>) -> Empty:
  +obj: Index.At(3n) = Structural.contains_fiber_obj(6n,Index.At(3n),Candidate.config(keep_disjoint),d,p,w)
  empty_member_absurd(Pair.LinkPair<Index.At(3n),Index.At(3n)>,Empty,Pair.LinkPair{p,obj},
    (%hrel : Structural.Member<Pair.LinkPair<Index.At(3n),Index.At(3n)>,_,Pair.LinkPair{p,obj}>
     contains_fiber_mem(6n,Index.At(3n),Candidate.config(keep_disjoint),d,p,w)))

def mult_c3(+keep_disjoint: Bool, +p: Index.At(3n), ep: {Candidate.o_book() == p : Index.At(3n)}) ->
    Range.InRange(Structural.ContainsFiber<6n,Index.At(3n),Candidate.config(keep_disjoint),Source.c3(),p>,
      Index.At(3n),Structural.contains_fiber_key(6n,Index.At(3n),Candidate.config(keep_disjoint),Source.c3(),p),Source.range_0_2()):
  match keep_disjoint:
    case True{}:
      empty_in_range(
        Structural.ContainsFiber<6n,Index.At(3n),Candidate.config(True{}),Source.c3(),p>,
        Index.At(3n),
        Structural.contains_fiber_key(6n,Index.At(3n),Candidate.config(True{}),Source.c3(),p),
        Source.range_0_2(),
        w => cfib_empty_absurd(True{},Source.c3(),p,{==},w),
        w => cfib_empty_absurd(True{},Source.c3(),p,{==},w),
        (Unit{},Unit{}))
    case False{}:
      singleton_in_range(
        Structural.ContainsFiber<6n,Index.At(3n),Candidate.config(False{}),Source.c3(),p>,
        Index.At(3n),
        Structural.contains_fiber_key(6n,Index.At(3n),Candidate.config(False{}),Source.c3(),p),
        Source.range_0_2(),
        Structural.ContainsFiber{Candidate.o_book(),
          (%ep : Structural.Member<Pair.LinkPair<Index.At(3n),Index.At(3n)>,
             Candidate.singleton_pair(Candidate.o_book(),Candidate.o_book()),Pair.LinkPair{_,Candidate.o_book()}>
           singleton_member(Pair.LinkPair<Index.At(3n),Index.At(3n)>,Pair.LinkPair{Candidate.o_book(),Candidate.o_book()}))},
        Candidate.o_book(),
        w => cfib_singleton_obj(False{},Source.c3(),Candidate.o_book(),Candidate.o_book(),p,{==},w),
        w => cfib_singleton_obj(False{},Source.c3(),Candidate.o_book(),Candidate.o_book(),p,{==},w),
        w => cfib_singleton_obj(False{},Source.c3(),Candidate.o_book(),Candidate.o_book(),p,{==},w),
        w => cfib_singleton_obj(False{},Source.c3(),Candidate.o_book(),Candidate.o_book(),p,{==},w),
        (Unit{},Unit{}))

def mult_at(+keep_disjoint: Bool, +d: Index.At(6n), +c: Index.At(6n),
    hpar: {Core.row_parent(6n,Source.core(),d) == Some{c} : Maybe<&2,Index.At(6n)>},
    +p: Index.At(3n), hp: Structural.InHead(6n,Index.At(3n),Candidate.config(keep_disjoint),c,p)) ->
    Range.InRange(Structural.ContainsFiber<6n,Index.At(3n),Candidate.config(keep_disjoint),d,p>,
      Index.At(3n),Structural.contains_fiber_key(6n,Index.At(3n),Candidate.config(keep_disjoint),d,p),
      Core.row_mult(6n,Source.core(),d)):
  match d:
    case Index.ZeroIndex{}:
      Index.absurd(Range.InRange(Structural.ContainsFiber<6n,Index.At(3n),Candidate.config(keep_disjoint),Source.c0(),p>,
        Index.At(3n),Structural.contains_fiber_key(6n,Index.At(3n),Candidate.config(keep_disjoint),Source.c0(),p),
        Core.row_mult(6n,Source.core(),Source.c0())),Bridge.none_some_empty(Index.At(6n),c,hpar))
    case Index.NextIndex{Index.ZeroIndex{}}:
      singleton_in_range(
        Structural.ContainsFiber<6n,Index.At(3n),Candidate.config(keep_disjoint),Source.c1(),p>,
        Index.At(3n),
        Structural.contains_fiber_key(6n,Index.At(3n),Candidate.config(keep_disjoint),Source.c1(),p),
        Source.range_1_2(),
        Structural.ContainsFiber{Candidate.o_book(),
          (%singleton_member_eq(Index.At(3n),Candidate.o_root(),p,
              (%Equal.sym(Index.At(6n),Source.c0(),c,
                  Equal.cong(Maybe<&2,Index.At(6n)>,Index.At(6n),o => FamilyRef.get(Index.At(6n),o,Source.c0()),Some{Source.c0()},Some{c},hpar)) :
                 Structural.InHead(6n,Index.At(3n),Candidate.config(keep_disjoint),_,p)
               hp)) :
             Structural.Member<Pair.LinkPair<Index.At(3n),Index.At(3n)>,
               Candidate.singleton_pair(Candidate.o_root(),Candidate.o_book()),Pair.LinkPair{_,Candidate.o_book()}>
           singleton_member(Pair.LinkPair<Index.At(3n),Index.At(3n)>,Pair.LinkPair{Candidate.o_root(),Candidate.o_book()}))},
        Candidate.o_book(),
        w => cfib_singleton_obj(keep_disjoint,Source.c1(),Candidate.o_root(),Candidate.o_book(),p,{==},w),
        w => cfib_singleton_obj(keep_disjoint,Source.c1(),Candidate.o_root(),Candidate.o_book(),p,{==},w),
        w => cfib_singleton_obj(keep_disjoint,Source.c1(),Candidate.o_root(),Candidate.o_book(),p,{==},w),
        w => cfib_singleton_obj(keep_disjoint,Source.c1(),Candidate.o_root(),Candidate.o_book(),p,{==},w),
        (Unit{},Unit{}))
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      singleton_in_range(
        Structural.ContainsFiber<6n,Index.At(3n),Candidate.config(keep_disjoint),Source.c2(),p>,
        Index.At(3n),
        Structural.contains_fiber_key(6n,Index.At(3n),Candidate.config(keep_disjoint),Source.c2(),p),
        Source.range_1_2(),
        Structural.ContainsFiber{Candidate.o_chap(),
          (%singleton_member_eq(Index.At(3n),Candidate.o_book(),p,
              (%Equal.sym(Index.At(6n),Source.c1(),c,
                  Equal.cong(Maybe<&2,Index.At(6n)>,Index.At(6n),o => FamilyRef.get(Index.At(6n),o,Source.c1()),Some{Source.c1()},Some{c},hpar)) :
                 Structural.InHead(6n,Index.At(3n),Candidate.config(keep_disjoint),_,p)
               hp)) :
             Structural.Member<Pair.LinkPair<Index.At(3n),Index.At(3n)>,
               Candidate.singleton_pair(Candidate.o_book(),Candidate.o_chap()),Pair.LinkPair{_,Candidate.o_chap()}>
           singleton_member(Pair.LinkPair<Index.At(3n),Index.At(3n)>,Pair.LinkPair{Candidate.o_book(),Candidate.o_chap()}))},
        Candidate.o_chap(),
        w => cfib_singleton_obj(keep_disjoint,Source.c2(),Candidate.o_book(),Candidate.o_chap(),p,{==},w),
        w => cfib_singleton_obj(keep_disjoint,Source.c2(),Candidate.o_book(),Candidate.o_chap(),p,{==},w),
        w => cfib_singleton_obj(keep_disjoint,Source.c2(),Candidate.o_book(),Candidate.o_chap(),p,{==},w),
        w => cfib_singleton_obj(keep_disjoint,Source.c2(),Candidate.o_book(),Candidate.o_chap(),p,{==},w),
        (Unit{},Unit{}))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      mult_c3(keep_disjoint,p,
        singleton_member_eq(Index.At(3n),Candidate.o_book(),p,
          (%Equal.sym(Index.At(6n),Source.c1(),c,
              Equal.cong(Maybe<&2,Index.At(6n)>,Index.At(6n),o => FamilyRef.get(Index.At(6n),o,Source.c1()),Some{Source.c1()},Some{c},hpar)) :
             Structural.InHead(6n,Index.At(3n),Candidate.config(keep_disjoint),_,p)
           hp)))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}:
      Index.absurd(Range.InRange(Structural.ContainsFiber<6n,Index.At(3n),Candidate.config(keep_disjoint),Source.c4(),p>,
        Index.At(3n),Structural.contains_fiber_key(6n,Index.At(3n),Candidate.config(keep_disjoint),Source.c4(),p),
        Core.row_mult(6n,Source.core(),Source.c4())),Bridge.none_some_empty(Index.At(6n),c,hpar))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}:
      Index.absurd(Range.InRange(Structural.ContainsFiber<6n,Index.At(3n),Candidate.config(keep_disjoint),Source.c5(),p>,
        Index.At(3n),Structural.contains_fiber_key(6n,Index.At(3n),Candidate.config(keep_disjoint),Source.c5(),p),
        Core.row_mult(6n,Source.core(),Source.c5())),Bridge.none_some_empty(Index.At(6n),c,hpar))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}}:
      Index.absurd(Range.InRange(Structural.ContainsFiber<6n,Index.At(3n),Candidate.config(keep_disjoint),
        Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}},p>,
        Index.At(3n),Structural.contains_fiber_key(6n,Index.At(3n),Candidate.config(keep_disjoint),
          Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}},p),
        Core.row_mult(6n,Source.core(),
          Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}})),emp)

def multiplicities(+keep_disjoint: Bool) -> Structural.Multiplicities(6n,Index.At(3n),Source.core(),Candidate.config(keep_disjoint)):
  d => c => hpar => p => hp => mult_at(keep_disjoint,d,c,hpar,p,hp)

def local_conditions(+keep_disjoint: Bool) -> Bridge.LocalConditions(6n,Index.At(3n),Source.core(),Candidate.config(keep_disjoint)):
  (inherits(keep_disjoint),
   (parents(keep_disjoint),
    (references(keep_disjoint),
     (keys(keep_disjoint),
      multiplicities(keep_disjoint)))))

def local_conditions_copies(+k: Nat, +keep_disjoint: Bool) ->
    Structural.Copies(k,Bridge.LocalConditions(6n,Index.At(3n),Source.core(),Candidate.config(keep_disjoint))):
  match k:
    case 0n: Unit{}
    case 1n+p: (local_conditions(keep_disjoint),local_conditions_copies(p,keep_disjoint))

def local_is_model(+keep_disjoint: Bool) ->
    Bridge.LocalIsModel(6n,Index.At(3n),Source.core(),
      Interpret.interpret_code(6n,Index.At(3n),Source.core(),Candidate.config(keep_disjoint))):
  Bridge.local_model(6n,Index.At(3n),Source.core(),Candidate.config(keep_disjoint),Source.core_supported(),
    typed_copies(3n,keep_disjoint),
    admitted_copies(13n,keep_disjoint),
    local_conditions_copies(4n,keep_disjoint),
    batch_contains_heads(keep_disjoint),
    batch_deref_targets(keep_disjoint),
    batch_deref_targets(keep_disjoint))

def local_is_model_copies(+k: Nat, +keep_disjoint: Bool) ->
    Structural.Copies(k,Bridge.LocalIsModel(6n,Index.At(3n),Source.core(),
      Interpret.interpret_code(6n,Index.At(3n),Source.core(),Candidate.config(keep_disjoint)))):
  match k:
    case 0n: Unit{}
    case 1n+p: (local_is_model(keep_disjoint),local_is_model_copies(p,keep_disjoint))

def compiled_is_model(+keep_disjoint: Bool) ->
    Bridge.CompiledIsModel(Source.ast(),Source.c0(),Source.hnodup(),Source.attachments(),Source.constraint_free(),
      Index.At(3n),Bridge.interpret_ast_code(Source.ast(),Source.c0(),Index.At(3n),Candidate.config(keep_disjoint))):
  Bridge.compiled_bank_of(Source.ast(),Source.c0(),Source.hnodup(),Source.attachments(),Source.constraint_free(),
    Index.At(3n),Candidate.config(keep_disjoint),
    local_is_model(keep_disjoint))

# ============================================================================
# Section 3: GlobalConditions, StructuralSatisfies, SatisfiesAST (True{} & False{})
# ============================================================================

def root_not_in_nonroot(+d: Index.At(6n),
    hne: {d == Source.c0() : Index.At(6n)} -> Empty,
    mem: Structural.InHead(6n,Index.At(3n),Candidate.config(True{}),d,Candidate.o_root())) -> Empty:
  match d:
    case Index.ZeroIndex{}: hne({==})
    case Index.NextIndex{Index.ZeroIndex{}}:
      idx3_eq_absurd(Candidate.o_book(),Candidate.o_root(),{==},singleton_member_eq(Index.At(3n),Candidate.o_book(),Candidate.o_root(),mem))
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      idx3_eq_absurd(Candidate.o_chap(),Candidate.o_root(),{==},singleton_member_eq(Index.At(3n),Candidate.o_chap(),Candidate.o_root(),mem))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      empty_member_absurd(Index.At(3n),Empty,Candidate.o_root(),mem)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}:
      idx3_eq_absurd(Candidate.o_book(),Candidate.o_root(),{==},singleton_member_eq(Index.At(3n),Candidate.o_book(),Candidate.o_root(),mem))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}:
      empty_member_absurd(Index.At(3n),Empty,Candidate.o_root(),mem)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}}:
      Index.absurd(Empty,emp)

def root_cover_obj(+x: Index.At(3n)) ->
    Either<&1,&1,{x == Candidate.o_root() : Index.At(3n)},
      &d: Index.At(6n) -> (({d == Source.c0() : Index.At(6n)} -> Empty) &
        Structural.InHead(6n,Index.At(3n),Candidate.config(True{}),d,x))>:
  match x:
    case Index.ZeroIndex{}: Inl{{==}}
    case Index.NextIndex{Index.ZeroIndex{}}:
      Inr{(Source.c1(),(eq => idx6_eq_absurd(Source.c1(),Source.c0(),{==},eq),singleton_member(Index.At(3n),Candidate.o_book())))}
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      Inr{(Source.c2(),(eq => idx6_eq_absurd(Source.c2(),Source.c0(),{==},eq),singleton_member(Index.At(3n),Candidate.o_chap())))}
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}:
      Index.absurd(Either<&1,&1,{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}} == Candidate.o_root() : Index.At(3n)},
        &d: Index.At(6n) -> (({d == Source.c0() : Index.At(6n)} -> Empty) &
          Structural.InHead(6n,Index.At(3n),Candidate.config(True{}),d,Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}))>,emp)

def rooted_true() -> Structural.Rooted(6n,Index.At(3n),Source.core(),Candidate.config(True{})):
  ((singleton_member(Index.At(3n),Candidate.o_root()),
    x => hx => Equal.sym(Index.At(3n),Candidate.o_root(),x,singleton_member_eq(Index.At(3n),Candidate.o_root(),x,hx))),
   (d => hne => mem => root_not_in_nonroot(d,hne,mem),
    x => root_cover_obj(x)))

def sub_of_c4_eq(+c: Index.At(6n),
    hsup: {Core.row_super(6n,Source.core(),c) == Some{Source.c4()} : Maybe<&2,Index.At(6n)>}) ->
    {c == Source.c1() : Index.At(6n)}:
  match c:
    case Index.ZeroIndex{}: Index.absurd({Source.c0() == Source.c1() : Index.At(6n)},Bridge.none_some_empty(Index.At(6n),Source.c4(),hsup))
    case Index.NextIndex{Index.ZeroIndex{}}: {==}
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}: Index.absurd({Source.c2() == Source.c1() : Index.At(6n)},Bridge.none_some_empty(Index.At(6n),Source.c4(),hsup))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}: Index.absurd({Source.c3() == Source.c1() : Index.At(6n)},Bridge.none_some_empty(Index.At(6n),Source.c4(),hsup))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}: Index.absurd({Source.c4() == Source.c1() : Index.At(6n)},Bridge.none_some_empty(Index.At(6n),Source.c4(),hsup))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}: Index.absurd({Source.c5() == Source.c1() : Index.At(6n)},Bridge.none_some_empty(Index.At(6n),Source.c4(),hsup))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}}:
      Index.absurd({Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}} == Source.c1() : Index.At(6n)},emp)

def no_sub_of_c5(+c: Index.At(6n),
    hsup: {Core.row_super(6n,Source.core(),c) == Some{Source.c5()} : Maybe<&2,Index.At(6n)>}) -> Empty:
  match c:
    case Index.ZeroIndex{}: Bridge.none_some_empty(Index.At(6n),Source.c5(),hsup)
    case Index.NextIndex{Index.ZeroIndex{}}:
      idx6_eq_absurd(Source.c4(),Source.c5(),{==},
        Equal.cong(Maybe<&2,Index.At(6n)>,Index.At(6n),o => FamilyRef.get(Index.At(6n),o,Source.c4()),Some{Source.c4()},Some{Source.c5()},hsup))
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}: Bridge.none_some_empty(Index.At(6n),Source.c5(),hsup)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}: Bridge.none_some_empty(Index.At(6n),Source.c5(),hsup)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}: Bridge.none_some_empty(Index.At(6n),Source.c5(),hsup)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}: Bridge.none_some_empty(Index.At(6n),Source.c5(),hsup)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}}: emp

def abstracts_at_true(+d: Index.At(6n),
    habs: {Core.row_abstract(6n,Source.core(),d) == True{} : Bool}) ->
    (Structural.AbstractCoverAt(6n,Index.At(3n),Source.core(),Candidate.config(True{}),d) &
     Structural.AbstractDisjointAt(6n,Index.At(3n),Source.core(),Candidate.config(True{}),d)):
  match d:
    case Index.ZeroIndex{}: Index.absurd(Structural.AbstractCoverAt(6n,Index.At(3n),Source.core(),Candidate.config(True{}),Source.c0()) & Structural.AbstractDisjointAt(6n,Index.At(3n),Source.core(),Candidate.config(True{}),Source.c0()),Logic.false_true(habs))
    case Index.NextIndex{Index.ZeroIndex{}}: Index.absurd(Structural.AbstractCoverAt(6n,Index.At(3n),Source.core(),Candidate.config(True{}),Source.c1()) & Structural.AbstractDisjointAt(6n,Index.At(3n),Source.core(),Candidate.config(True{}),Source.c1()),Logic.false_true(habs))
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}: Index.absurd(Structural.AbstractCoverAt(6n,Index.At(3n),Source.core(),Candidate.config(True{}),Source.c2()) & Structural.AbstractDisjointAt(6n,Index.At(3n),Source.core(),Candidate.config(True{}),Source.c2()),Logic.false_true(habs))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}: Index.absurd(Structural.AbstractCoverAt(6n,Index.At(3n),Source.core(),Candidate.config(True{}),Source.c3()) & Structural.AbstractDisjointAt(6n,Index.At(3n),Source.core(),Candidate.config(True{}),Source.c3()),Logic.false_true(habs))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}:
      (x => hx =>
         (Source.c1(),({==},
           cast_in_head(True{},Source.c1(),Candidate.o_book(),x,
             singleton_member_eq(Index.At(3n),Candidate.o_book(),x,hx),
             singleton_member(Index.At(3n),Candidate.o_book())))),
       c => e => hc => he => hne => x => hcx => hex =>
         hne(Equal.trans(Index.At(6n),c,Source.c1(),e,
           sub_of_c4_eq(c,hc),Equal.sym(Index.At(6n),e,Source.c1(),sub_of_c4_eq(e,he)))))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}:
      (x => hx =>
         empty_member_absurd(Index.At(3n),
           &c: Index.At(6n) -> ({Core.row_super(6n,Source.core(),c) == Some{Source.c5()} : Maybe<&2,Index.At(6n)>} &
             Structural.InHead(6n,Index.At(3n),Candidate.config(True{}),c,x)),
           x,hx),
       c => e => hc => he => hne => x => hcx => hex => no_sub_of_c5(c,hc))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}}:
      Index.absurd(Structural.AbstractCoverAt(6n,Index.At(3n),Source.core(),Candidate.config(True{}),
        Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}}) &
        Structural.AbstractDisjointAt(6n,Index.At(3n),Source.core(),Candidate.config(True{}),
          Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}}),emp)

def abstracts_true() -> Structural.Abstracts(6n,Index.At(3n),Source.core(),Candidate.config(True{})):
  d => habs => abstracts_at_true(d,habs)

def book_child_obj_true_at(+cd: Index.At(6n), +p: Index.At(3n), +obj: Index.At(3n),
    is_c: {Core.row_parent(6n,Source.core(),cd) == Some{Source.c1()} : Maybe<&2,Index.At(6n)>},
    mem: Structural.InContains(6n,Index.At(3n),Candidate.config(True{}),cd,p,obj)) ->
    {Candidate.o_chap() == obj : Index.At(3n)}:
  match cd:
    case Index.ZeroIndex{}: Index.absurd({Candidate.o_chap() == obj : Index.At(3n)},Bridge.none_some_empty(Index.At(6n),Source.c1(),is_c))
    case Index.NextIndex{Index.ZeroIndex{}}:
      Index.absurd({Candidate.o_chap() == obj : Index.At(3n)},
        idx6_eq_absurd(Source.c0(),Source.c1(),{==},
          Equal.cong(Maybe<&2,Index.At(6n)>,Index.At(6n),o => FamilyRef.get(Index.At(6n),o,Source.c0()),Some{Source.c0()},Some{Source.c1()},is_c)))
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      pair_eq_right(Index.At(3n),Index.At(3n),Candidate.o_book(),Candidate.o_chap(),p,obj,
        singleton_member_eq(Pair.LinkPair<Index.At(3n),Index.At(3n)>,Pair.LinkPair{Candidate.o_book(),Candidate.o_chap()},Pair.LinkPair{p,obj},mem))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      empty_member_absurd(Pair.LinkPair<Index.At(3n),Index.At(3n)>,{Candidate.o_chap() == obj : Index.At(3n)},Pair.LinkPair{p,obj},mem)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}:
      Index.absurd({Candidate.o_chap() == obj : Index.At(3n)},Bridge.none_some_empty(Index.At(6n),Source.c1(),is_c))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}:
      Index.absurd({Candidate.o_chap() == obj : Index.At(3n)},Bridge.none_some_empty(Index.At(6n),Source.c1(),is_c))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}}:
      Index.absurd({Candidate.o_chap() == obj : Index.At(3n)},emp)

def book_child_obj_true(+p: Index.At(3n),
    +w: Structural.ChildFiber<6n,Index.At(3n),Source.core(),Candidate.config(True{}),Source.c1(),p>) ->
    {Candidate.o_chap() == Structural.child_fiber_obj(6n,Index.At(3n),Source.core(),Candidate.config(True{}),Source.c1(),p,w) : Index.At(3n)}:
  book_child_obj_true_at(
    child_fiber_decl(6n,Index.At(3n),Source.core(),Candidate.config(True{}),Source.c1(),p,w),
    p,
    Structural.child_fiber_obj(6n,Index.At(3n),Source.core(),Candidate.config(True{}),Source.c1(),p,w),
    child_fiber_is_child(6n,Index.At(3n),Source.core(),Candidate.config(True{}),Source.c1(),p,w),
    child_fiber_mem(6n,Index.At(3n),Source.core(),Candidate.config(True{}),Source.c1(),p,w))

def groups_at_true(+d: Index.At(6n),
    hconc: {Core.row_abstract(6n,Source.core(),d) == False{} : Bool},
    +p: Index.At(3n), hp: Structural.InHead(6n,Index.At(3n),Candidate.config(True{}),d,p)) ->
    Range.InRange(Structural.ChildFiber<6n,Index.At(3n),Source.core(),Candidate.config(True{}),d,p>,
      Index.At(3n),Structural.child_fiber_key(6n,Index.At(3n),Source.core(),Candidate.config(True{}),d,p),
      Core.group_at(6n,Source.core(),d)):
  match d:
    case Index.ZeroIndex{}:
      Range.zero_unbounded(Structural.ChildFiber<6n,Index.At(3n),Source.core(),Candidate.config(True{}),Source.c0(),p>,
        Index.At(3n),Structural.child_fiber_key(6n,Index.At(3n),Source.core(),Candidate.config(True{}),Source.c0(),p))
    case Index.NextIndex{Index.ZeroIndex{}}:
      singleton_in_range(
        Structural.ChildFiber<6n,Index.At(3n),Source.core(),Candidate.config(True{}),Source.c1(),p>,
        Index.At(3n),
        Structural.child_fiber_key(6n,Index.At(3n),Source.core(),Candidate.config(True{}),Source.c1(),p),
        Source.range_1_2(),
        Structural.ChildFiber{Source.c2(),Candidate.o_chap(),{==},
          (%singleton_member_eq(Index.At(3n),Candidate.o_book(),p,hp) :
             Structural.Member<Pair.LinkPair<Index.At(3n),Index.At(3n)>,
               Candidate.singleton_pair(Candidate.o_book(),Candidate.o_chap()),Pair.LinkPair{_,Candidate.o_chap()}>
           singleton_member(Pair.LinkPair<Index.At(3n),Index.At(3n)>,Pair.LinkPair{Candidate.o_book(),Candidate.o_chap()}))},
        Candidate.o_chap(),
        w => book_child_obj_true(p,w),
        w => book_child_obj_true(p,w),
        w => book_child_obj_true(p,w),
        w => book_child_obj_true(p,w),
        (Unit{},Unit{}))
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      Range.zero_unbounded(Structural.ChildFiber<6n,Index.At(3n),Source.core(),Candidate.config(True{}),Source.c2(),p>,
        Index.At(3n),Structural.child_fiber_key(6n,Index.At(3n),Source.core(),Candidate.config(True{}),Source.c2(),p))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      Range.zero_unbounded(Structural.ChildFiber<6n,Index.At(3n),Source.core(),Candidate.config(True{}),Source.c3(),p>,
        Index.At(3n),Structural.child_fiber_key(6n,Index.At(3n),Source.core(),Candidate.config(True{}),Source.c3(),p))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}:
      Index.absurd(Range.InRange(Structural.ChildFiber<6n,Index.At(3n),Source.core(),Candidate.config(True{}),Source.c4(),p>,
        Index.At(3n),Structural.child_fiber_key(6n,Index.At(3n),Source.core(),Candidate.config(True{}),Source.c4(),p),
        Core.group_at(6n,Source.core(),Source.c4())),Logic.false_true(Equal.sym(Bool,True{},False{},hconc)))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}:
      Index.absurd(Range.InRange(Structural.ChildFiber<6n,Index.At(3n),Source.core(),Candidate.config(True{}),Source.c5(),p>,
        Index.At(3n),Structural.child_fiber_key(6n,Index.At(3n),Source.core(),Candidate.config(True{}),Source.c5(),p),
        Core.group_at(6n,Source.core(),Source.c5())),Logic.false_true(Equal.sym(Bool,True{},False{},hconc)))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}}:
      Index.absurd(Range.InRange(Structural.ChildFiber<6n,Index.At(3n),Source.core(),Candidate.config(True{}),
        Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}},p>,
        Index.At(3n),Structural.child_fiber_key(6n,Index.At(3n),Source.core(),Candidate.config(True{}),
          Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}},p),
        Core.group_at(6n,Source.core(),
          Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}})),emp)

def groups_true() -> Structural.Groups(6n,Index.At(3n),Source.core(),Candidate.config(True{})):
  d => hconc => p => hp => groups_at_true(d,hconc,p,hp)

# DeclarationDisjoint on config(True{}): tag each declaration's unique ambient element when nonempty.
def decl_expected_obj(+d: Index.At(6n)) -> Index.At(3n):
  match d:
    case Index.ZeroIndex{}: Candidate.o_root()
    case Index.NextIndex{Index.ZeroIndex{}}: Candidate.o_book()
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}: Candidate.o_chap()
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}: Candidate.o_root()
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}: Candidate.o_book()
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}: Candidate.o_root()
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}}:
      Index.absurd(Index.At(3n),emp)

def head_mem_to_expected(+d: Index.At(6n), +x: Index.At(3n),
    hx: Structural.InHead(6n,Index.At(3n),Candidate.config(True{}),d,x)) ->
    {decl_expected_obj(d) == x : Index.At(3n)}:
  match d:
    case Index.ZeroIndex{}: singleton_member_eq(Index.At(3n),Candidate.o_root(),x,hx)
    case Index.NextIndex{Index.ZeroIndex{}}: singleton_member_eq(Index.At(3n),Candidate.o_book(),x,hx)
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}: singleton_member_eq(Index.At(3n),Candidate.o_chap(),x,hx)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      empty_member_absurd(Index.At(3n),{Candidate.o_root() == x : Index.At(3n)},x,hx)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}:
      singleton_member_eq(Index.At(3n),Candidate.o_book(),x,hx)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}:
      empty_member_absurd(Index.At(3n),{Candidate.o_root() == x : Index.At(3n)},x,hx)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}}:
      Index.absurd({decl_expected_obj(Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}}) == x : Index.At(3n)},emp)

def active_decl_check(+d: Index.At(6n)) -> Bool:
  match d:
    case Index.ZeroIndex{}: True{}
    case Index.NextIndex{Index.ZeroIndex{}}: True{}
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}: True{}
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}: False{}
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}: True{}
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}: False{}
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}}:
      Index.absurd(Bool,emp)

def head_mem_to_active(+d: Index.At(6n), +x: Index.At(3n),
    hx: Structural.InHead(6n,Index.At(3n),Candidate.config(True{}),d,x)) ->
    {active_decl_check(d) == True{} : Bool}:
  match d:
    case Index.ZeroIndex{}: {==}
    case Index.NextIndex{Index.ZeroIndex{}}: {==}
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}: {==}
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      empty_member_absurd(Index.At(3n),{False{} == True{} : Bool},x,hx)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}: {==}
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}:
      empty_member_absurd(Index.At(3n),{False{} == True{} : Bool},x,hx)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}}:
      Index.absurd({active_decl_check(Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}}) == True{} : Bool},emp)

def active_same_obj_comparable(+d: Index.At(6n), +e: Index.At(6n),
    hd: {active_decl_check(d) == True{} : Bool},
    he: {active_decl_check(e) == True{} : Bool},
    hsame: {Core.idx_eq(3n,decl_expected_obj(d),decl_expected_obj(e)) == True{} : Bool}) ->
    {Bool.or(Core.decide_ancestor(6n,Source.core(),d,e),Core.decide_ancestor(6n,Source.core(),e,d)) == True{} : Bool}:
  match d:
    case Index.ZeroIndex{}:
      match e:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{Index.ZeroIndex{}}: Index.absurd({False{} == True{} : Bool},Logic.false_true(hsame))
        case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}: Index.absurd({False{} == True{} : Bool},Logic.false_true(hsame))
        case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}: Index.absurd({False{} == True{} : Bool},Logic.false_true(he))
        case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}: Index.absurd({False{} == True{} : Bool},Logic.false_true(hsame))
        case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}: Index.absurd({False{} == True{} : Bool},Logic.false_true(he))
        case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp2}}}}}}:
          Index.absurd({Bool.or(Core.decide_ancestor(6n,Source.core(),Source.c0(),Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp2}}}}}}),Core.decide_ancestor(6n,Source.core(),Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp2}}}}}},Source.c0())) == True{} : Bool},emp2)
    case Index.NextIndex{Index.ZeroIndex{}}:
      match e:
        case Index.ZeroIndex{}: Index.absurd({False{} == True{} : Bool},Logic.false_true(hsame))
        case Index.NextIndex{Index.ZeroIndex{}}: {==}
        case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}: Index.absurd({False{} == True{} : Bool},Logic.false_true(hsame))
        case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}: Index.absurd({False{} == True{} : Bool},Logic.false_true(he))
        case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}: {==}
        case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}: Index.absurd({False{} == True{} : Bool},Logic.false_true(he))
        case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp2}}}}}}:
          Index.absurd({Bool.or(Core.decide_ancestor(6n,Source.core(),Source.c1(),Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp2}}}}}}),Core.decide_ancestor(6n,Source.core(),Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp2}}}}}},Source.c1())) == True{} : Bool},emp2)
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      match e:
        case Index.ZeroIndex{}: Index.absurd({False{} == True{} : Bool},Logic.false_true(hsame))
        case Index.NextIndex{Index.ZeroIndex{}}: Index.absurd({False{} == True{} : Bool},Logic.false_true(hsame))
        case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}: {==}
        case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}: Index.absurd({False{} == True{} : Bool},Logic.false_true(he))
        case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}: Index.absurd({False{} == True{} : Bool},Logic.false_true(hsame))
        case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}: Index.absurd({False{} == True{} : Bool},Logic.false_true(he))
        case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp2}}}}}}:
          Index.absurd({Bool.or(Core.decide_ancestor(6n,Source.core(),Source.c2(),Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp2}}}}}}),Core.decide_ancestor(6n,Source.core(),Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp2}}}}}},Source.c2())) == True{} : Bool},emp2)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      Index.absurd({Bool.or(Core.decide_ancestor(6n,Source.core(),Source.c3(),e),Core.decide_ancestor(6n,Source.core(),e,Source.c3())) == True{} : Bool},Logic.false_true(hd))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}:
      match e:
        case Index.ZeroIndex{}: Index.absurd({False{} == True{} : Bool},Logic.false_true(hsame))
        case Index.NextIndex{Index.ZeroIndex{}}: {==}
        case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}: Index.absurd({False{} == True{} : Bool},Logic.false_true(hsame))
        case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}: Index.absurd({False{} == True{} : Bool},Logic.false_true(he))
        case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}: {==}
        case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}: Index.absurd({False{} == True{} : Bool},Logic.false_true(he))
        case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp2}}}}}}:
          Index.absurd({Bool.or(Core.decide_ancestor(6n,Source.core(),Source.c4(),Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp2}}}}}}),Core.decide_ancestor(6n,Source.core(),Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp2}}}}}},Source.c4())) == True{} : Bool},emp2)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}:
      Index.absurd({Bool.or(Core.decide_ancestor(6n,Source.core(),Source.c5(),e),Core.decide_ancestor(6n,Source.core(),e,Source.c5())) == True{} : Bool},Logic.false_true(hd))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp1}}}}}}:
      Index.absurd({Bool.or(Core.decide_ancestor(6n,Source.core(),Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp1}}}}}},e),Core.decide_ancestor(6n,Source.core(),e,Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp1}}}}}})) == True{} : Bool},emp1)

def or_ancestors_sound_step(+d: Index.At(6n), +e: Index.At(6n),
    sp: Either<&2,&2,{Core.decide_ancestor(6n,Source.core(),d,e) == True{} : Bool},{Core.decide_ancestor(6n,Source.core(),e,d) == True{} : Bool}>) ->
    Either<&2,&2,Core.Ancestor<6n,Source.core(),d,e>,Core.Ancestor<6n,Source.core(),e,d>>:
  match sp:
    case Inl{hde}: Inl{Core.ancestor_decide_sound(6n,Source.core(),d,e,hde)}
    case Inr{hed}: Inr{Core.ancestor_decide_sound(6n,Source.core(),e,d,hed)}

def bool_in_head_dup(+d: Index.At(6n), +x: Index.At(3n),
    h: Structural.InHead(6n,Index.At(3n),Candidate.config(True{}),d,x)) ->
    (Structural.InHead(6n,Index.At(3n),Candidate.config(True{}),d,x) &
     Structural.InHead(6n,Index.At(3n),Candidate.config(True{}),d,x)):
  +hv: Structural.InHead(6n,Index.At(3n),Candidate.config(True{}),d,x) = h
  (hv,hv)

def disjoint_true() -> Structural.DeclarationDisjoint(6n,Index.At(3n),Source.core(),Candidate.config(True{})):
  d => e => x => hd => he =>
    +hdv: Structural.InHead(6n,Index.At(3n),Candidate.config(True{}),d,x) = hd
    +hev: Structural.InHead(6n,Index.At(3n),Candidate.config(True{}),e,x) = he
    or_ancestors_sound_step(d,e,Core.or_split(
      Core.decide_ancestor(6n,Source.core(),d,e),
      Core.decide_ancestor(6n,Source.core(),e,d),
      active_same_obj_comparable(d,e,
        head_mem_to_active(d,x,hdv),
        head_mem_to_active(e,x,hev),
        Core.idx_eq_complete(3n,decl_expected_obj(d),decl_expected_obj(e),
          Equal.trans(Index.At(3n),decl_expected_obj(d),x,decl_expected_obj(e),
            head_mem_to_expected(d,x,hdv),
            Equal.sym(Index.At(3n),decl_expected_obj(e),x,head_mem_to_expected(e,x,hev)))))))

def global_conditions_true() -> Bridge.GlobalConditions(6n,Index.At(3n),Source.core(),Candidate.config(True{})):
  (rooted_true(),(abstracts_true(),(groups_true(),disjoint_true())))

def satisfies_true() -> Structural.StructuralSatisfies<6n,Index.At(3n),Source.core(),Candidate.config(True{})>:
  Bridge.structural_split_of(6n,Index.At(3n),Source.core(),Candidate.config(True{}),
    typed(True{}),global_conditions_true(),local_conditions(True{}))

def satisfies_true_copies(+k: Nat) ->
    Structural.Copies(k,Structural.StructuralSatisfies<6n,Index.At(3n),Source.core(),Candidate.config(True{})>):
  match k:
    case 0n: Unit{}
    case 1n+p: (satisfies_true(),satisfies_true_copies(p))

# [itest->req~clafer-effective-core~1]
def satisfies_ast_true() ->
    Bridge.SatisfiesAST(Source.ast(),Source.c0(),Source.hnodup(),Source.attachments(),
      Source.constraint_free(),Index.At(3n),Candidate.config(True{})):
  Bridge.erasure_correspondence_of(Source.ast(),Source.c0(),Source.hnodup(),Source.attachments(),
    Source.constraint_free(),Source.core_supported(),Index.At(3n),Candidate.config(True{}),
    admitted_copies(13n,True{}),
    batch_contains_heads(True{}),
    batch_deref_targets(True{}),
    batch_deref_targets(True{}),
    satisfies_true_copies(7n))

def pullback_raw_eq() ->
    {Bridge.pullback_decl_id(6n,Index.At(3n),Candidate.raw_decl_config(),Core.core_ids(6n,Source.core())) ==
     Candidate.config(True{}) : Structural.Configuration<6n,Index.At(3n)>}:
  {==}

# [itest->req~clafer-effective-core~1]
def equal_erasure_alt_satisfies() ->
    Bridge.SatisfiesAST(Source.ast_alt(),Source.c0(),Source.hnodup_alt(),Source.attachments_alt(),
      Source.constraint_free_alt(),Index.At(3n),
      Bridge.pullback_decl_id(6n,Index.At(3n),Candidate.raw_decl_config(),Core.core_ids(6n,Source.core_alt()))):
  Bridge.equal_erasure_satisfaction_to(
    Source.ast(),Source.c0(),Source.hnodup(),Source.attachments(),Source.constraint_free(),Source.core_supported(),
    Source.ast_alt(),Source.c0(),Source.hnodup_alt(),Source.attachments_alt(),Source.constraint_free_alt(),Source.core_alt_supported(),
    Source.same_erasure(),
    Index.At(3n),Candidate.raw_decl_config(),
    admitted_copies(13n,True{}),
    batch_contains_heads(True{}),
    batch_deref_targets(True{}),
    batch_deref_targets(True{}),
    satisfies_true_copies(7n))

# Negative witnesses when keep_disjoint == False{} (Book and Extra share o_book!).
def overlap_compiled_model_accepted() ->
    Bridge.CompiledIsModel(Source.ast(),Source.c0(),Source.hnodup(),Source.attachments(),Source.constraint_free(),
      Index.At(3n),Bridge.interpret_ast_code(Source.ast(),Source.c0(),Index.At(3n),Candidate.config(False{}))):
  compiled_is_model(False{})

def selected_compiled_model_accepted() ->
    Bridge.CompiledIsModel(Source.ast(),Source.c0(),Source.hnodup(),Source.attachments(),Source.constraint_free(),
      Index.At(3n),Bridge.interpret_ast_code(Source.ast(),Source.c0(),Index.At(3n),Candidate.selected_config())):
  compiled_is_model(Candidate.preserve_disjointness())

def selected_disjoint_observation(keep: Bool) -> Nat:
  match keep:
    case True{}: 1n
    case False{}: 0n

def selected_is_disjoint() -> Nat:
  selected_disjoint_observation(Candidate.preserve_disjointness())

def overlap_cmp_absurd(cmp: Either<&2,&2,Core.Ancestor<6n,Source.core(),Source.c1(),Source.c3()>,
    Core.Ancestor<6n,Source.core(),Source.c3(),Source.c1()>>) -> Empty:
  match cmp:
    case Inl{a13}:
      Logic.false_true(Core.ancestor_decide_complete(6n,Source.core(),Source.c1(),Source.c3(),a13))
    case Inr{a31}:
      Logic.false_true(Core.ancestor_decide_complete(6n,Source.core(),Source.c3(),Source.c1(),a31))

def overlap_disjoint_rejected(
    dd: Structural.DeclarationDisjoint(6n,Index.At(3n),Source.core(),Candidate.config(False{}))) -> Empty:
  overlap_cmp_absurd(dd(Source.c1(),Source.c3(),Candidate.o_book(),
    singleton_member(Index.At(3n),Candidate.o_book()),
    singleton_member(Index.At(3n),Candidate.o_book())))

def overlap_satisfies_rejected(
    sat: Structural.StructuralSatisfies<6n,Index.At(3n),Source.core(),Candidate.config(False{})>) -> Empty:
  match sat:
    case Structural.StructuralSatisfies{ty,ro,inh,ab,pa,re,ke,mu,gr,dd}:
      overlap_disjoint_rejected(dd)

def overlap_satisfies_ast_rejected(
    sat_ast: Bridge.SatisfiesAST(Source.ast(),Source.c0(),Source.hnodup(),Source.attachments(),
      Source.constraint_free(),Index.At(3n),Candidate.config(False{}))) -> Empty:
  match sat_ast:
    case (ty,((ro,(ab,(gr,dd))),cm)):
      overlap_disjoint_rejected(dd)

# ============================================================================
# Section 4: Aggregate Abstract Multiplicity ([utest->req~abstract-multiplicity~1])
# ============================================================================

# [utest->req~abstract-multiplicity~1]
def abstract_mult_omitted_holds() ->
    AbstractMultiplicity.Holds(6n,Index.At(3n),Source.core_parents(),Source.core_abstracts(),
      AbstractMultiplicity.none_ranges(6n),Candidate.config(True{})):
  AbstractMultiplicity.omitted(6n,Index.At(3n),Source.core_parents(),Source.core_abstracts(),Candidate.config(True{}))

def head_member_c4_eq(+w: AbstractMultiplicity.HeadMember<6n,Index.At(3n),Candidate.config(True{}),Source.c4()>) ->
    {Candidate.o_book() == AbstractMultiplicity.head_member_obj(6n,Index.At(3n),Candidate.config(True{}),Source.c4(),w) : Index.At(3n)}:
  singleton_member_eq(Index.At(3n),Candidate.o_book(),
    AbstractMultiplicity.head_member_obj(6n,Index.At(3n),Candidate.config(True{}),Source.c4(),w),
    head_member_mem(6n,Index.At(3n),Candidate.config(True{}),Source.c4(),w))

def head_member_c5_absurd(+w: AbstractMultiplicity.HeadMember<6n,Index.At(3n),Candidate.config(True{}),Source.c5()>) -> Empty:
  empty_member_absurd(Index.At(3n),Empty,
    AbstractMultiplicity.head_member_obj(6n,Index.At(3n),Candidate.config(True{}),Source.c5(),w),
    head_member_mem(6n,Index.At(3n),Candidate.config(True{}),Source.c5(),w))

def c4_head_iso() ->
    BatchedIso.Iso<Unit,Unit,
      AbstractMultiplicity.HeadMember<6n,Index.At(3n),Candidate.config(True{}),Source.c4()>,
      Index.At(1n),Index.At(3n),Index.At(1n),
      Embedding.point(AbstractMultiplicity.HeadMember<6n,Index.At(3n),Candidate.config(True{}),Source.c4()>),
      Embedding.point(Index.At(1n)),
      AbstractMultiplicity.head_member_key(6n,Index.At(3n),Candidate.config(True{}),Source.c4()),
      Fn.identity(Index.At(1n))>:
  singleton_point_iso(
    AbstractMultiplicity.HeadMember<6n,Index.At(3n),Candidate.config(True{}),Source.c4()>,
    Index.At(3n),
    AbstractMultiplicity.head_member_key(6n,Index.At(3n),Candidate.config(True{}),Source.c4()),
    AbstractMultiplicity.HeadMember{Candidate.o_book(),singleton_member(Index.At(3n),Candidate.o_book())},
    Candidate.o_book(),
    w => head_member_c4_eq(w),
    w => head_member_c4_eq(w))

def c5_head_iso() ->
    BatchedIso.Iso<Unit,Unit,
      AbstractMultiplicity.HeadMember<6n,Index.At(3n),Candidate.config(True{}),Source.c5()>,
      Index.At(0n),Index.At(3n),Index.At(0n),
      Embedding.point(AbstractMultiplicity.HeadMember<6n,Index.At(3n),Candidate.config(True{}),Source.c5()>),
      Embedding.point(Index.At(0n)),
      AbstractMultiplicity.head_member_key(6n,Index.At(3n),Candidate.config(True{}),Source.c5()),
      Fn.identity(Index.At(0n))>:
  empty_point_iso(
    AbstractMultiplicity.HeadMember<6n,Index.At(3n),Candidate.config(True{}),Source.c5()>,
    Index.At(3n),
    AbstractMultiplicity.head_member_key(6n,Index.At(3n),Candidate.config(True{}),Source.c5()),
    w => head_member_c5_absurd(w))

def abstract_mult_exact_at(+d: Index.At(6n),
    habs: {Finite.get(Bool,6n,Source.core_abstracts(),d) == True{} : Bool}) ->
    AbstractMultiplicity.HoldsAt(6n,Index.At(3n),
      Finite.get(Maybe<&2,Index.At(6n)>,6n,Source.core_parents(),d),
      AbstractMultiplicity.range(Finite.get(Maybe<&2,Builtin.Range>,6n,Source.authored_abstract_ok(),d)),
      Candidate.config(True{}),d):
  match d:
    case Index.ZeroIndex{}: Index.absurd(AbstractMultiplicity.Global(6n,Index.At(3n),Candidate.config(True{}),Source.c0(),AbstractMultiplicity.unrestricted()),Logic.false_true(habs))
    case Index.NextIndex{Index.ZeroIndex{}}: Index.absurd(AbstractMultiplicity.PerParent(6n,Index.At(3n),Candidate.config(True{}),Source.c1(),Source.c0(),AbstractMultiplicity.unrestricted()),Logic.false_true(habs))
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}: Index.absurd(AbstractMultiplicity.PerParent(6n,Index.At(3n),Candidate.config(True{}),Source.c2(),Source.c1(),AbstractMultiplicity.unrestricted()),Logic.false_true(habs))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}: Index.absurd(AbstractMultiplicity.PerParent(6n,Index.At(3n),Candidate.config(True{}),Source.c3(),Source.c1(),AbstractMultiplicity.unrestricted()),Logic.false_true(habs))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}:
      AbstractMultiplicity.global_fin_of(6n,Index.At(3n),Candidate.config(True{}),Source.c4(),
        Source.range_1_1(),1n,c4_head_iso(),c4_head_iso(),(Unit{},Unit{}))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}:
      AbstractMultiplicity.global_fin_of(6n,Index.At(3n),Candidate.config(True{}),Source.c5(),
        Source.range_0_0(),0n,c5_head_iso(),c5_head_iso(),(Unit{},Unit{}))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}}:
      Index.absurd(AbstractMultiplicity.HoldsAt(6n,Index.At(3n),
        Finite.get(Maybe<&2,Index.At(6n)>,6n,Source.core_parents(),
          Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}}),
        AbstractMultiplicity.range(Finite.get(Maybe<&2,Builtin.Range>,6n,Source.authored_abstract_ok(),
          Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}})),
        Candidate.config(True{}),
        Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}}),emp)

# [utest->req~abstract-multiplicity~1]
def abstract_mult_exact_holds() ->
    AbstractMultiplicity.Holds(6n,Index.At(3n),Source.core_parents(),Source.core_abstracts(),
      Source.authored_abstract_ok(),Candidate.config(True{})):
  d => habs => abstract_mult_exact_at(d,habs)

def le_2_1_absurd(c: Order.LE(2n,1n) & Order.LE(1n,2n)) -> Empty:
  match c:
    case (hlo,hhi): hlo

# [utest->req~abstract-multiplicity~1]
def abstract_mult_tight_rejected(
    h: AbstractMultiplicity.Holds(6n,Index.At(3n),Source.core_parents(),Source.core_abstracts(),
      Source.authored_abstract_bad(),Candidate.config(True{}))) -> Empty:
  le_2_1_absurd(
    AbstractMultiplicity.global_fin_to(6n,Index.At(3n),Candidate.config(True{}),Source.c4(),
      Source.range_2_2(),1n,c4_head_iso(),c4_head_iso(),h(Source.c4(),{==})))

# ============================================================================
# Section 5: Reachability & Ambient Object Renaming
# ============================================================================

def abstract_cover_slot_true(+d: Index.At(6n)) ->
    Structural.AbstractCoverSlot(6n,Index.At(3n),Source.core(),Candidate.config(True{}),d):
  habs =>
    Normalization.with_pair_type(
      Structural.AbstractCoverAt(6n,Index.At(3n),Source.core(),Candidate.config(True{}),d),
      Structural.AbstractDisjointAt(6n,Index.At(3n),Source.core(),Candidate.config(True{}),d),
      Structural.AbstractCoverAt(6n,Index.At(3n),Source.core(),Candidate.config(True{}),d),
      abstracts_at_true(d,habs),
      cov => disj => cov)

def abstract_cover_table_true() ->
    Structural.AbstractCoverTable(6n,Index.At(3n),Source.core(),Candidate.config(True{})):
  (abstract_cover_slot_true(Source.c0()),
  (abstract_cover_slot_true(Source.c1()),
  (abstract_cover_slot_true(Source.c2()),
  (abstract_cover_slot_true(Source.c3()),
  (abstract_cover_slot_true(Source.c4()),
  (abstract_cover_slot_true(Source.c5()),Unit{}))))))

def parent_step_at_true(+d: Index.At(6n), +p: Index.At(6n),
    hpar: {Core.row_parent(6n,Source.core(),d) == Some{p} : Maybe<&2,Index.At(6n)>},
    +x: Index.At(3n), hx: Structural.InHead(6n,Index.At(3n),Candidate.config(True{}),d,x)) ->
    (&y: Index.At(3n) -> (Structural.InContains(6n,Index.At(3n),Candidate.config(True{}),d,y,x) &
      Structural.InHead(6n,Index.At(3n),Candidate.config(True{}),p,y))):
  match d:
    case Index.ZeroIndex{}:
      Index.absurd(&y: Index.At(3n) -> (Structural.InContains(6n,Index.At(3n),Candidate.config(True{}),Source.c0(),y,x) & Structural.InHead(6n,Index.At(3n),Candidate.config(True{}),p,y)),
        Bridge.none_some_empty(Index.At(6n),p,hpar))
    case Index.NextIndex{Index.ZeroIndex{}}:
      (Candidate.o_root(),
       ((%singleton_member_eq(Index.At(3n),Candidate.o_book(),x,hx) :
           Structural.Member<Pair.LinkPair<Index.At(3n),Index.At(3n)>,Candidate.singleton_pair(Candidate.o_root(),Candidate.o_book()),Pair.LinkPair{Candidate.o_root(),_}>
         singleton_member(Pair.LinkPair<Index.At(3n),Index.At(3n)>,Pair.LinkPair{Candidate.o_root(),Candidate.o_book()})),
        (%Equal.cong(Maybe<&2,Index.At(6n)>,Index.At(6n),o => FamilyRef.get(Index.At(6n),o,Source.c0()),Some{Source.c0()},Some{p},hpar) :
           Structural.InHead(6n,Index.At(3n),Candidate.config(True{}),_,Candidate.o_root())
         singleton_member(Index.At(3n),Candidate.o_root()))))
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      (Candidate.o_book(),
       ((%singleton_member_eq(Index.At(3n),Candidate.o_chap(),x,hx) :
           Structural.Member<Pair.LinkPair<Index.At(3n),Index.At(3n)>,Candidate.singleton_pair(Candidate.o_book(),Candidate.o_chap()),Pair.LinkPair{Candidate.o_book(),_}>
         singleton_member(Pair.LinkPair<Index.At(3n),Index.At(3n)>,Pair.LinkPair{Candidate.o_book(),Candidate.o_chap()})),
        (%Equal.cong(Maybe<&2,Index.At(6n)>,Index.At(6n),o => FamilyRef.get(Index.At(6n),o,Source.c1()),Some{Source.c1()},Some{p},hpar) :
           Structural.InHead(6n,Index.At(3n),Candidate.config(True{}),_,Candidate.o_book())
         singleton_member(Index.At(3n),Candidate.o_book()))))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      empty_member_absurd(Index.At(3n),
        &y: Index.At(3n) -> (Structural.InContains(6n,Index.At(3n),Candidate.config(True{}),Source.c3(),y,x) & Structural.InHead(6n,Index.At(3n),Candidate.config(True{}),p,y)),
        x,hx)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}:
      Index.absurd(&y: Index.At(3n) -> (Structural.InContains(6n,Index.At(3n),Candidate.config(True{}),Source.c4(),y,x) & Structural.InHead(6n,Index.At(3n),Candidate.config(True{}),p,y)),
        Bridge.none_some_empty(Index.At(6n),p,hpar))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}:
      Index.absurd(&y: Index.At(3n) -> (Structural.InContains(6n,Index.At(3n),Candidate.config(True{}),Source.c5(),y,x) & Structural.InHead(6n,Index.At(3n),Candidate.config(True{}),p,y)),
        Bridge.none_some_empty(Index.At(6n),p,hpar))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}}:
      Index.absurd(&y: Index.At(3n) -> (Structural.InContains(6n,Index.At(3n),Candidate.config(True{}),
        Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}},y,x) &
        Structural.InHead(6n,Index.At(3n),Candidate.config(True{}),p,y)),emp)

def parent_step_slot_true(+d: Index.At(6n)) ->
    Structural.ParentStepSlot(6n,Index.At(3n),Source.core(),Candidate.config(True{}),d):
  p => hpar => x => hx => parent_step_at_true(d,p,hpar,x,hx)

def parent_step_table_true() ->
    Structural.ParentStepTable(6n,Index.At(3n),Source.core(),Candidate.config(True{})):
  (parent_step_slot_true(Source.c0()),
  (parent_step_slot_true(Source.c1()),
  (parent_step_slot_true(Source.c2()),
  (parent_step_slot_true(Source.c3()),
  (parent_step_slot_true(Source.c4()),
  (parent_step_slot_true(Source.c5()),Unit{}))))))

def all_objects_reachable(+u: Index.At(3n)) ->
    Structural.Reaches<6n,Index.At(3n),Candidate.config(True{}),u>:
  Structural.structural_reaches(6n,Index.At(3n),Source.core(),Source.core_wf(),Source.core_supported(),
    Candidate.config(True{}),rooted_true(),abstract_cover_table_true(),parent_step_table_true(),u)

def perm_involutive(+u: Index.At(3n)) -> {u == Candidate.perm_obj(Candidate.perm_obj(u)) : Index.At(3n)}:
  match u:
    case Index.ZeroIndex{}: {==}
    case Index.NextIndex{Index.ZeroIndex{}}: {==}
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}: {==}
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}:
      Index.absurd({Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}} ==
        Candidate.perm_obj(Candidate.perm_obj(Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}})) : Index.At(3n)},emp)

def map_perm_vec(+len: Nat, +us: Finite.Vec(Index.At(3n),len)) -> Finite.Vec(Index.At(3n),len):
  match len:
    case 0n: Unit{}
    case 1n+p:
      match us:
        case Finite.Cell{u,ut}: Finite.Cell{Candidate.perm_obj(u),map_perm_vec(p,ut)}

def map_perm_forth_rel(+len: Nat, +us: Finite.Vec(Index.At(3n),len)) ->
    Structural.VecBijectionRel(Index.At(3n),Index.At(3n),Candidate.swap_bijection(),len,us,map_perm_vec(len,us)):
  match len:
    case 0n: Unit{}
    case 1n+p:
      match us:
        case Finite.Cell{u,ut}:
          Finite.Cell{Finite.Cell{{==},perm_involutive(u)},map_perm_forth_rel(p,ut)}

def map_perm_back_rel(+len: Nat, +vs: Finite.Vec(Index.At(3n),len)) ->
    Structural.VecBijectionRel(Index.At(3n),Index.At(3n),Candidate.swap_bijection(),len,map_perm_vec(len,vs),vs):
  match len:
    case 0n: Unit{}
    case 1n+p:
      match vs:
        case Finite.Cell{v,vt}:
          Finite.Cell{Finite.Cell{perm_involutive(v),{==}},map_perm_back_rel(p,vt)}

def swap_bijection_valid() ->
    Structural.BijectionValid<Index.At(3n),Index.At(3n),Candidate.swap_bijection()>:
  Structural.BijectionValid{
    len => us => (map_perm_vec(len,us),map_perm_forth_rel(len,us)),
    len => vs => (map_perm_vec(len,vs),map_perm_back_rel(len,vs))
  }

def swap_bijection_valid_copies(+k: Nat) ->
    Structural.Copies(k,Structural.BijectionValid<Index.At(3n),Index.At(3n),Candidate.swap_bijection()>):
  match k:
    case 0n: Unit{}
    case 1n+p: (swap_bijection_valid(),swap_bijection_valid_copies(p))

def renamed_satisfies() ->
    Structural.StructuralSatisfies<6n,Index.At(3n),Source.core(),
      Structural.rename(6n,Index.At(3n),Index.At(3n),Candidate.config(True{}),Candidate.swap_bijection(),Candidate.o_root())>:
  Structural.structural_rename_forward(6n,Index.At(3n),Index.At(3n),Source.core(),Candidate.config(True{}),
    Candidate.swap_bijection(),Candidate.o_root(),Finite.Cell{{==},{==}},
    swap_bijection_valid_copies(18n),
    satisfies_true())

# ============================================================================
# Section 6: SpanModel Normalization (Normalization.normalize_satisfies)
# ============================================================================

def span_graph() ->
    Graph.Code<Index.At(6n),FamOcc.MapId<Index.At(6n),Core.core_family(6n,Source.core())>,
      Vertex.Code<Index.At(3n)>,Arrow.Code<Index.At(3n)>>:
  Interpret.interpret_code(6n,Index.At(3n),Source.core(),Candidate.config(True{}))

def span_adm() -> Normalization.NormAdm(6n,Index.At(3n),Source.core(),span_graph()):
  Normalization.with_pair_type(
    Graph.Valid(Index.At(6n),FamOcc.MapId<Index.At(6n),Core.core_family(6n,Source.core())>,
      Vertex.Code<Index.At(3n)>,Arrow.Code<Index.At(3n)>,
      LocalBank.graph(Index.At(6n),Core.core_family(6n,Source.core())),
      Binding.shape(Index.At(3n)),span_graph()),
    Normalization.NormAdm(6n,Index.At(3n),Source.core(),span_graph()),
    Normalization.NormAdm(6n,Index.At(3n),Source.core(),span_graph()),
    Interpret.interpret_admitted(6n,Index.At(3n),Source.core(),Candidate.config(True{}),
      admitted(True{}),admitted(True{}),admitted(True{})),
    gv => adm => adm)

def span_adm_copies(+k: Nat) ->
    Structural.Copies(k,Normalization.NormAdm(6n,Index.At(3n),Source.core(),span_graph())):
  match k:
    case 0n: Unit{}
    case 1n+p: (span_adm(),span_adm_copies(p))

def span_table_aligned() ->
    Normalization.TableAligned(6n,Index.At(3n),Source.core(),span_graph(),Candidate.span_table()):
  Finite.Cell{Normalization.SlotAligned{{==},Normalization.HeadSlotInactive{{==},{==}},Normalization.DerefSlotInactive{{==},{==}},Normalization.TargetSlotNoParent{{==}},Normalization.InclSlotInactive{{==}}},
  Finite.Cell{Normalization.SlotAligned{{==},Normalization.HeadSlotActive{{==},{==},{==},{==},{==},{==},{==}},Normalization.DerefSlotInactive{{==},{==}},Normalization.TargetSlotNoRef{{==}},Normalization.InclSlotActive{Source.c4(),{==},{==},{==},{==}}},
  Finite.Cell{Normalization.SlotAligned{{==},Normalization.HeadSlotActive{{==},{==},{==},{==},{==},{==},{==}},Normalization.DerefSlotActive{{==},{==},{==},{==}},Normalization.TargetSlotActive{{==},{==},{==},{==},{==}},Normalization.InclSlotInactive{{==}}},
  Finite.Cell{Normalization.SlotAligned{{==},Normalization.HeadSlotActive{{==},{==},{==},{==},{==},{==},{==}},Normalization.DerefSlotInactive{{==},{==}},Normalization.TargetSlotNoRef{{==}},Normalization.InclSlotInactive{{==}}},
  Finite.Cell{Normalization.SlotAligned{{==},Normalization.HeadSlotInactive{{==},{==}},Normalization.DerefSlotInactive{{==},{==}},Normalization.TargetSlotNoParent{{==}},Normalization.InclSlotInactive{{==}}},
  Finite.Cell{Normalization.SlotAligned{{==},Normalization.HeadSlotInactive{{==},{==}},Normalization.DerefSlotInactive{{==},{==}},Normalization.TargetSlotNoParent{{==}},Normalization.InclSlotInactive{{==}}},Unit{}}}}}}}

def unit_batch_inj(-A: Data, +a: A, +len: Nat,
    +xs: Finite.Vec(Vertex.Box<Unit>,len), +ys: Finite.Vec(Vertex.Box<Unit>,len)) ->
    Normalization.VecCarrierEq(Vertex.Box<Unit>,len,xs,ys):
  match len:
    case 0n: Unit{}
    case 1n+p:
      match xs:
        case Finite.Cell{x,xt}:
          match ys:
            case Finite.Cell{y,yt}:
              Finite.Cell{box_unit_eq(x,y),unit_batch_inj(A,a,p,xt,yt)}

def empty_batch_inj(-A: Data, +len: Nat,
    +xs: Finite.Vec(Vertex.Box<Empty>,len), +ys: Finite.Vec(Vertex.Box<Empty>,len)) ->
    Normalization.VecCarrierEq(Vertex.Box<Empty>,len,xs,ys):
  match len:
    case 0n: Unit{}
    case 1n+p:
      match xs:
        case Finite.Cell{bx,xt}:
          Index.absurd(Normalization.VecCarrierEq(Vertex.Box<Empty>,1n+p,Finite.Cell{bx,xt},ys),Vertex.unbox(Empty,bx))

def idx6_elim(-P: Index.At(6n) -> Type, +d: Index.At(6n),
    p0: P(Source.c0()),
    p1: P(Source.c1()),
    p2: P(Source.c2()),
    p3: P(Source.c3()),
    p4: P(Source.c4()),
    p5: P(Source.c5())) -> P(d):
  match d:
    case Index.ZeroIndex{}: p0
    case Index.NextIndex{Index.ZeroIndex{}}: p1
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}: p2
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}: p3
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}: p4
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}: p5
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}}:
      Index.absurd(P(Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}}),emp)

def SpanBatchInjMotive(d: Index.At(6n)) -> Type:
  Normalization.BatchInjective(Index.At(3n),Normalization.tab_head(6n,Index.At(3n),Candidate.span_table(),d))

def span_batch_inj_at(+d: Index.At(6n)) -> SpanBatchInjMotive(d):
  idx6_elim(SpanBatchInjMotive,d,
    len => xs => ys => eqs => unit_batch_inj(Index.At(3n),Candidate.o_root(),len,xs,ys),
    len => xs => ys => eqs => unit_batch_inj(Index.At(3n),Candidate.o_book(),len,xs,ys),
    len => xs => ys => eqs => unit_batch_inj(Index.At(3n),Candidate.o_chap(),len,xs,ys),
    len => xs => ys => eqs => empty_batch_inj(Index.At(3n),len,xs,ys),
    len => xs => ys => eqs => unit_batch_inj(Index.At(3n),Candidate.o_book(),len,xs,ys),
    len => xs => ys => eqs => empty_batch_inj(Index.At(3n),len,xs,ys))

def unit_emb_box_eq(+u: Index.At(3n), +bx: Vertex.Box<Unit>) ->
    {u == Candidate.const_unit(Index.At(3n),u,Vertex.unbox(Unit,bx)) : Index.At(3n)}:
  match bx:
    case Vertex.Box{ux}:
      match ux:
        case Unit{}: {==}

def unit_emb_vec_at(+u: Index.At(3n), +len: Nat, +xs: Finite.Vec(Vertex.Box<Unit>,len)) ->
    Structural.VecAt(Vertex.Box<Unit>,Index.At(3n),
      Vertex.embedding(Index.At(3n),Candidate.singleton_vertex(u)),
      len,xs,const_h_vec(Index.At(3n),u,len)):
  match len:
    case 0n: Unit{}
    case 1n+p:
      match xs:
        case Finite.Cell{x,xt}: Finite.Cell{unit_emb_box_eq(u,x),unit_emb_vec_at(u,p,xt)}

def unit_emb_batch_real(+u: Index.At(3n)) ->
    Structural.BatchRealizes(Vertex.Box<Unit>,Index.At(3n),Vertex.embedding(Index.At(3n),Candidate.singleton_vertex(u))):
  len => xs => (const_h_vec(Index.At(3n),u,len),unit_emb_vec_at(u,len,xs))

def empty_emb_batch_real() ->
    Structural.BatchRealizes(Vertex.Box<Empty>,Index.At(3n),Vertex.embedding(Index.At(3n),Candidate.empty_vertex())):
  len => xs => Normalization.empty_batch_arrow_realizes_vec(Index.At(3n),len,xs)

def map_rlink_left_vec(-src: Vertex.Code<Index.At(3n)>, -dst: Vertex.Code<Index.At(3n)>,
    -rel: Vertex.Code<Pair.LinkPair<Index.At(3n),Index.At(3n)>>,
    +len: Nat,
    +xs: Finite.Vec(Vertex.Box<Interpret.RestrictedLink<Index.At(3n),src,dst,rel>>,len)) ->
    Finite.Vec(Vertex.Carrier(Index.At(3n),src),len):
  match len:
    case 0n: Unit{}
    case 1n+p:
      match xs:
        case Finite.Cell{bx,xt}:
          Finite.Cell{
            Interpret.rlink_left(Index.At(3n),src,dst,rel,Vertex.unbox(Interpret.RestrictedLink<Index.At(3n),src,dst,rel>,bx)),
            map_rlink_left_vec(src,dst,rel,p,xt)}

def map_rlink_left_at(-src: Vertex.Code<Index.At(3n)>, -dst: Vertex.Code<Index.At(3n)>,
    -rel: Vertex.Code<Pair.LinkPair<Index.At(3n),Index.At(3n)>>,
    +len: Nat,
    +xs: Finite.Vec(Vertex.Box<Interpret.RestrictedLink<Index.At(3n),src,dst,rel>>,len)) ->
    Structural.VecAt(Vertex.Box<Interpret.RestrictedLink<Index.At(3n),src,dst,rel>>,
      Vertex.Carrier(Index.At(3n),src),
      Raw.source(Vertex.Carrier(Index.At(3n),src),Vertex.Carrier(Index.At(3n),dst),
        Vertex.Box<Interpret.RestrictedLink<Index.At(3n),src,dst,rel>>,
        Arrow.wrap_span(Vertex.Carrier(Index.At(3n),src),Vertex.Carrier(Index.At(3n),dst),
          Interpret.RestrictedLink<Index.At(3n),src,dst,rel>,
          Interpret.rel_span(Index.At(3n),src,dst,rel))),
      len,xs,map_rlink_left_vec(src,dst,rel,len,xs)):
  match len:
    case 0n: Unit{}
    case 1n+p:
      match xs:
        case Finite.Cell{bx,xt}:
          Finite.Cell{{==},map_rlink_left_at(src,dst,rel,p,xt)}

def map_rlink_right_vec(-src: Vertex.Code<Index.At(3n)>, -dst: Vertex.Code<Index.At(3n)>,
    -rel: Vertex.Code<Pair.LinkPair<Index.At(3n),Index.At(3n)>>,
    +len: Nat,
    +xs: Finite.Vec(Vertex.Box<Interpret.RestrictedLink<Index.At(3n),src,dst,rel>>,len)) ->
    Finite.Vec(Vertex.Carrier(Index.At(3n),dst),len):
  match len:
    case 0n: Unit{}
    case 1n+p:
      match xs:
        case Finite.Cell{bx,xt}:
          Finite.Cell{
            Interpret.rlink_right(Index.At(3n),src,dst,rel,Vertex.unbox(Interpret.RestrictedLink<Index.At(3n),src,dst,rel>,bx)),
            map_rlink_right_vec(src,dst,rel,p,xt)}

def map_rlink_right_at(-src: Vertex.Code<Index.At(3n)>, -dst: Vertex.Code<Index.At(3n)>,
    -rel: Vertex.Code<Pair.LinkPair<Index.At(3n),Index.At(3n)>>,
    +len: Nat,
    +xs: Finite.Vec(Vertex.Box<Interpret.RestrictedLink<Index.At(3n),src,dst,rel>>,len)) ->
    Structural.VecAt(Vertex.Box<Interpret.RestrictedLink<Index.At(3n),src,dst,rel>>,
      Vertex.Carrier(Index.At(3n),dst),
      Raw.target(Vertex.Carrier(Index.At(3n),src),Vertex.Carrier(Index.At(3n),dst),
        Vertex.Box<Interpret.RestrictedLink<Index.At(3n),src,dst,rel>>,
        Arrow.wrap_span(Vertex.Carrier(Index.At(3n),src),Vertex.Carrier(Index.At(3n),dst),
          Interpret.RestrictedLink<Index.At(3n),src,dst,rel>,
          Interpret.rel_span(Index.At(3n),src,dst,rel))),
      len,xs,map_rlink_right_vec(src,dst,rel,len,xs)):
  match len:
    case 0n: Unit{}
    case 1n+p:
      match xs:
        case Finite.Cell{bx,xt}:
          Finite.Cell{{==},map_rlink_right_at(src,dst,rel,p,xt)}

def pack_batch_arrow_realizes(-U: Data, +arrow: Arrow.Code<U>,
    rs: Structural.BatchRealizes(Arrow.Head(U,arrow),Vertex.Carrier(U,Arrow.source(U,arrow)),
      Raw.source(Vertex.Carrier(U,Arrow.source(U,arrow)),Vertex.Carrier(U,Arrow.target(U,arrow)),Arrow.Head(U,arrow),Arrow.span(U,arrow))),
    rt: Structural.BatchRealizes(Arrow.Head(U,arrow),Vertex.Carrier(U,Arrow.target(U,arrow)),
      Raw.target(Vertex.Carrier(U,Arrow.source(U,arrow)),Vertex.Carrier(U,Arrow.target(U,arrow)),Arrow.Head(U,arrow),Arrow.span(U,arrow))),
    es: Structural.BatchRealizes(Vertex.Carrier(U,Arrow.source(U,arrow)),U,Vertex.embedding(U,Arrow.source(U,arrow))),
    et: Structural.BatchRealizes(Vertex.Carrier(U,Arrow.target(U,arrow)),U,Vertex.embedding(U,Arrow.target(U,arrow)))) ->
    Normalization.BatchArrowRealizes(U,arrow):
  ((rs,rt),(es,et))

def rlink_left_batch_real(-src: Vertex.Code<Index.At(3n)>, -dst: Vertex.Code<Index.At(3n)>,
    -rel: Vertex.Code<Pair.LinkPair<Index.At(3n),Index.At(3n)>>,
    +len: Nat,
    +xs: Finite.Vec(Vertex.Box<Interpret.RestrictedLink<Index.At(3n),src,dst,rel>>,len)) ->
    (&ys: Finite.Vec(Vertex.Carrier(Index.At(3n),src),len) ->
      Structural.VecAt(Vertex.Box<Interpret.RestrictedLink<Index.At(3n),src,dst,rel>>,
        Vertex.Carrier(Index.At(3n),src),
        Raw.source(Vertex.Carrier(Index.At(3n),src),Vertex.Carrier(Index.At(3n),dst),
          Vertex.Box<Interpret.RestrictedLink<Index.At(3n),src,dst,rel>>,
          Arrow.wrap_span(Vertex.Carrier(Index.At(3n),src),Vertex.Carrier(Index.At(3n),dst),
            Interpret.RestrictedLink<Index.At(3n),src,dst,rel>,
            Interpret.rel_span(Index.At(3n),src,dst,rel))),
        len,xs,ys)):
  (map_rlink_left_vec(src,dst,rel,len,xs),map_rlink_left_at(src,dst,rel,len,xs))

def rlink_right_batch_real(-src: Vertex.Code<Index.At(3n)>, -dst: Vertex.Code<Index.At(3n)>,
    -rel: Vertex.Code<Pair.LinkPair<Index.At(3n),Index.At(3n)>>,
    +len: Nat,
    +xs: Finite.Vec(Vertex.Box<Interpret.RestrictedLink<Index.At(3n),src,dst,rel>>,len)) ->
    (&ys: Finite.Vec(Vertex.Carrier(Index.At(3n),dst),len) ->
      Structural.VecAt(Vertex.Box<Interpret.RestrictedLink<Index.At(3n),src,dst,rel>>,
        Vertex.Carrier(Index.At(3n),dst),
        Raw.target(Vertex.Carrier(Index.At(3n),src),Vertex.Carrier(Index.At(3n),dst),
          Vertex.Box<Interpret.RestrictedLink<Index.At(3n),src,dst,rel>>,
          Arrow.wrap_span(Vertex.Carrier(Index.At(3n),src),Vertex.Carrier(Index.At(3n),dst),
            Interpret.RestrictedLink<Index.At(3n),src,dst,rel>,
            Interpret.rel_span(Index.At(3n),src,dst,rel))),
        len,xs,ys)):
  (map_rlink_right_vec(src,dst,rel,len,xs),map_rlink_right_at(src,dst,rel,len,xs))

def SpanBatchArrowMotive(d: Index.At(6n)) -> Type:
  Normalization.BatchArrowRealizes(Index.At(3n),Normalization.tab_head_arrow(6n,Index.At(3n),Candidate.span_table(),d))

def span_batch_arrow_real_at(+d: Index.At(6n)) -> SpanBatchArrowMotive(d):
  idx6_elim(SpanBatchArrowMotive,d,
    pack_batch_arrow_realizes(Index.At(3n),Normalization.tab_head_arrow(6n,Index.At(3n),Candidate.span_table(),Source.c0()),
      Normalization.empty_batch_arrow_realizes_vec(Vertex.Box<Unit>),
      Normalization.empty_batch_arrow_realizes_vec(Vertex.Box<Unit>),
      unit_emb_batch_real(Candidate.o_root()),unit_emb_batch_real(Candidate.o_root())),
    pack_batch_arrow_realizes(Index.At(3n),Normalization.tab_head_arrow(6n,Index.At(3n),Candidate.span_table(),Source.c1()),
      rlink_left_batch_real(Candidate.singleton_vertex(Candidate.o_root()),Candidate.singleton_vertex(Candidate.o_book()),Candidate.singleton_pair(Candidate.o_root(),Candidate.o_book())),
      rlink_right_batch_real(Candidate.singleton_vertex(Candidate.o_root()),Candidate.singleton_vertex(Candidate.o_book()),Candidate.singleton_pair(Candidate.o_root(),Candidate.o_book())),
      unit_emb_batch_real(Candidate.o_root()),unit_emb_batch_real(Candidate.o_book())),
    pack_batch_arrow_realizes(Index.At(3n),Normalization.tab_head_arrow(6n,Index.At(3n),Candidate.span_table(),Source.c2()),
      rlink_left_batch_real(Candidate.singleton_vertex(Candidate.o_book()),Candidate.singleton_vertex(Candidate.o_chap()),Candidate.singleton_pair(Candidate.o_book(),Candidate.o_chap())),
      rlink_right_batch_real(Candidate.singleton_vertex(Candidate.o_book()),Candidate.singleton_vertex(Candidate.o_chap()),Candidate.singleton_pair(Candidate.o_book(),Candidate.o_chap())),
      unit_emb_batch_real(Candidate.o_book()),unit_emb_batch_real(Candidate.o_chap())),
    pack_batch_arrow_realizes(Index.At(3n),Normalization.tab_head_arrow(6n,Index.At(3n),Candidate.span_table(),Source.c3()),
      rlink_left_batch_real(Candidate.singleton_vertex(Candidate.o_book()),Candidate.empty_vertex(),Candidate.empty_pair()),
      rlink_right_batch_real(Candidate.singleton_vertex(Candidate.o_book()),Candidate.empty_vertex(),Candidate.empty_pair()),
      unit_emb_batch_real(Candidate.o_book()),empty_emb_batch_real()),
    pack_batch_arrow_realizes(Index.At(3n),Normalization.tab_head_arrow(6n,Index.At(3n),Candidate.span_table(),Source.c4()),
      Normalization.empty_batch_arrow_realizes_vec(Vertex.Box<Unit>),
      Normalization.empty_batch_arrow_realizes_vec(Vertex.Box<Unit>),
      unit_emb_batch_real(Candidate.o_book()),unit_emb_batch_real(Candidate.o_book())),
    pack_batch_arrow_realizes(Index.At(3n),Normalization.tab_head_arrow(6n,Index.At(3n),Candidate.span_table(),Source.c5()),
      Normalization.empty_batch_arrow_realizes_vec(Vertex.Box<Empty>),
      Normalization.empty_batch_arrow_realizes_vec(Vertex.Box<Empty>),
      empty_emb_batch_real(),empty_emb_batch_real()))

def pack_batch_table_inputs(+n: Nat, -U: Data, +tab: Normalization.ModelTable<n,U>,
    bi1: @+d: Index.At(n) -> Normalization.BatchInjective(U,Normalization.tab_head(n,U,tab,d)),
    bi2: @+d: Index.At(n) -> Normalization.BatchInjective(U,Normalization.tab_head(n,U,tab,d)),
    bar: @+d: Index.At(n) -> Normalization.BatchArrowRealizes(U,Normalization.tab_head_arrow(n,U,tab,d))) ->
    Normalization.BatchTableInputs(n,U,tab):
  (bi1,(bi2,bar))

def span_batch_table_inputs() ->
    Normalization.BatchTableInputs(6n,Index.At(3n),Candidate.span_table()):
  pack_batch_table_inputs(6n,Index.At(3n),Candidate.span_table(),
    span_batch_inj_at,span_batch_inj_at,span_batch_arrow_real_at)

def span_inverse_witness_at(+d: Index.At(6n),
    +hp: {FamilyRef.present(Index.At(6n),Core.row_parent(6n,Source.core(),d)) == True{} : Bool}) ->
    Normalization.InverseWitness<Index.At(3n),
      Normalization.inverse_formula_binding(6n,Index.At(3n),Source.core(),span_graph(),d,hp)>:
  +m: Core.Core<6n> = Source.core()
  +s: Structural.Configuration<6n,Index.At(3n)> = Candidate.config(True{})
  +pos: Index.At(6n) = Interpret.parent_or_self(6n,m,d)
  +pkt: Packet.Opposite<Index.At(3n)> = Interpret.inverse_packet(6n,Index.At(3n),m,s,d)
  Normalization.introduce_inverse_witness(Index.At(3n),pkt,
    Normalization.inverse_formula_binding(6n,Index.At(3n),m,span_graph(),d,hp),
    Bridge.opposite_packet_admitted(Index.At(3n),
      Structural.head_at(6n,Index.At(3n),s,pos),
      Structural.head_at(6n,Index.At(3n),s,d),
      Interpret.head_edge(6n,Index.At(3n),m,s,d),
      Interpret.parent_edge(6n,Index.At(3n),m,s,d),
      admitted_at(True{},pos),
      admitted_at(True{},d),
      Interpret.head_arrow_valid(6n,Index.At(3n),m,s,d,admitted_at(True{},pos),admitted_at(True{},d)),
      Interpret.parent_arrow_valid(6n,Index.At(3n),m,s,d,admitted_at(True{},d),admitted_at(True{},pos))),
    Interpret.parent_inverse(6n,Index.At(3n),m,s,d),
    Pair.LinkPair{
      Pair.LinkPair{
        Bridge.inverse_binding_same_v(6n,Index.At(3n),m,s,d,hp,Arity.Left{}),
        Bridge.inverse_binding_same_v(6n,Index.At(3n),m,s,d,hp,Arity.Right{})},
      Pair.LinkPair{
        Bridge.inverse_binding_same_e(6n,Index.At(3n),m,s,d,hp,False{}),
        Bridge.inverse_binding_same_e(6n,Index.At(3n),m,s,d,hp,True{})}})

def span_inverse_witnesses() ->
    Normalization.LocalInverseWitnesses(6n,Index.At(3n),Source.core(),span_graph()):
  span_inverse_witness_at

def span_inverse_witnesses_copies(+k: Nat) ->
    Structural.Copies(k,Normalization.LocalInverseWitnesses(6n,Index.At(3n),Source.core(),span_graph())):
  match k:
    case 0n: Unit{}
    case 1n+p: (span_inverse_witnesses(),span_inverse_witnesses_copies(p))

# GlobalConditions on Candidate.normalized_config(): heads match config(True{}) identically!
def norm_book_child_obj_at(+cd: Index.At(6n), +p: Index.At(3n), +obj: Index.At(3n),
    is_c: {Core.row_parent(6n,Source.core(),cd) == Some{Source.c1()} : Maybe<&2,Index.At(6n)>},
    mem: Structural.InContains(6n,Index.At(3n),Candidate.normalized_config(),cd,p,obj)) ->
    {Candidate.o_chap() == obj : Index.At(3n)}:
  match cd:
    case Index.ZeroIndex{}: Index.absurd({Candidate.o_chap() == obj : Index.At(3n)},Bridge.none_some_empty(Index.At(6n),Source.c1(),is_c))
    case Index.NextIndex{Index.ZeroIndex{}}:
      Index.absurd({Candidate.o_chap() == obj : Index.At(3n)},
        idx6_eq_absurd(Source.c0(),Source.c1(),{==},
          Equal.cong(Maybe<&2,Index.At(6n)>,Index.At(6n),o => FamilyRef.get(Index.At(6n),o,Source.c0()),Some{Source.c0()},Some{Source.c1()},is_c)))
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      singleton_member_eq(Index.At(3n),Candidate.o_chap(),obj,
        Normalization.ambient_member_right_head(Index.At(3n),
          Interpret.head_arrow(6n,Index.At(3n),Source.core(),Candidate.config(True{}),Source.c2()),
          Candidate.singleton_vertex(Candidate.o_chap()),{==},p,obj,mem))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      empty_member_absurd(Index.At(3n),{Candidate.o_chap() == obj : Index.At(3n)},obj,
        Normalization.ambient_member_right_head(Index.At(3n),
          Interpret.head_arrow(6n,Index.At(3n),Source.core(),Candidate.config(True{}),Source.c3()),
          Candidate.empty_vertex(),{==},p,obj,mem))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}:
      Index.absurd({Candidate.o_chap() == obj : Index.At(3n)},Bridge.none_some_empty(Index.At(6n),Source.c1(),is_c))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}:
      Index.absurd({Candidate.o_chap() == obj : Index.At(3n)},Bridge.none_some_empty(Index.At(6n),Source.c1(),is_c))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}}:
      Index.absurd({Candidate.o_chap() == obj : Index.At(3n)},emp)

def norm_book_child_obj(+p: Index.At(3n),
    +w: Structural.ChildFiber<6n,Index.At(3n),Source.core(),Candidate.normalized_config(),Source.c1(),p>) ->
    {Candidate.o_chap() == Structural.child_fiber_obj(6n,Index.At(3n),Source.core(),Candidate.normalized_config(),Source.c1(),p,w) : Index.At(3n)}:
  norm_book_child_obj_at(
    child_fiber_decl(6n,Index.At(3n),Source.core(),Candidate.normalized_config(),Source.c1(),p,w),
    p,
    Structural.child_fiber_obj(6n,Index.At(3n),Source.core(),Candidate.normalized_config(),Source.c1(),p,w),
    child_fiber_is_child(6n,Index.At(3n),Source.core(),Candidate.normalized_config(),Source.c1(),p,w),
    child_fiber_mem(6n,Index.At(3n),Source.core(),Candidate.normalized_config(),Source.c1(),p,w))

def norm_book_chap_ambient() ->
    Structural.InContains(6n,Index.At(3n),Candidate.normalized_config(),Source.c2(),Candidate.o_book(),Candidate.o_chap()):
  Structural.Member{
    Vertex.Box{
      Normalization.AmbientLink{
        Vertex.Box{
          Interpret.RestrictedLink{
            Vertex.Box{Unit{}},Vertex.Box{Unit{}},
            Candidate.o_book(),Candidate.o_chap(),
            {==},{==},
            singleton_member(Pair.LinkPair<Index.At(3n),Index.At(3n)>,Pair.LinkPair{Candidate.o_book(),Candidate.o_chap()})
          }},
        Vertex.Box{Unit{}},Vertex.Box{Unit{}},
        Candidate.o_book(),Candidate.o_chap(),
        {==},{==},{==},{==}
      }},
    {==}}

def NormGroupsSlotMotive(d: Index.At(6n)) -> Type:
  {Core.row_abstract(6n,Source.core(),d) == False{} : Bool} ->
  @+p: Index.At(3n) ->
  Structural.InHead(6n,Index.At(3n),Candidate.normalized_config(),d,p) ->
  Range.InRange(Structural.ChildFiber<6n,Index.At(3n),Source.core(),Candidate.normalized_config(),d,p>,
    Index.At(3n),Structural.child_fiber_key(6n,Index.At(3n),Source.core(),Candidate.normalized_config(),d,p),
    Core.group_at(6n,Source.core(),d))

def norm_groups_slot(+d: Index.At(6n)) -> NormGroupsSlotMotive(d):
  idx6_elim(NormGroupsSlotMotive,d,
    hconc => p => hp =>
      Range.zero_unbounded(Structural.ChildFiber<6n,Index.At(3n),Source.core(),Candidate.normalized_config(),Source.c0(),p>,
        Index.At(3n),Structural.child_fiber_key(6n,Index.At(3n),Source.core(),Candidate.normalized_config(),Source.c0(),p)),
    hconc => p => hp =>
      singleton_in_range(
        Structural.ChildFiber<6n,Index.At(3n),Source.core(),Candidate.normalized_config(),Source.c1(),p>,
        Index.At(3n),
        Structural.child_fiber_key(6n,Index.At(3n),Source.core(),Candidate.normalized_config(),Source.c1(),p),
        Source.range_1_2(),
        Structural.ChildFiber{Source.c2(),Candidate.o_chap(),{==},
          (%singleton_member_eq(Index.At(3n),Candidate.o_book(),p,hp) :
             Structural.InContains(6n,Index.At(3n),Candidate.normalized_config(),Source.c2(),_,Candidate.o_chap())
           norm_book_chap_ambient())},
        Candidate.o_chap(),
        w => norm_book_child_obj(p,w),
        w => norm_book_child_obj(p,w),
        w => norm_book_child_obj(p,w),
        w => norm_book_child_obj(p,w),
        (Unit{},Unit{})),
    hconc => p => hp =>
      Range.zero_unbounded(Structural.ChildFiber<6n,Index.At(3n),Source.core(),Candidate.normalized_config(),Source.c2(),p>,
        Index.At(3n),Structural.child_fiber_key(6n,Index.At(3n),Source.core(),Candidate.normalized_config(),Source.c2(),p)),
    hconc => p => hp =>
      Range.zero_unbounded(Structural.ChildFiber<6n,Index.At(3n),Source.core(),Candidate.normalized_config(),Source.c3(),p>,
        Index.At(3n),Structural.child_fiber_key(6n,Index.At(3n),Source.core(),Candidate.normalized_config(),Source.c3(),p)),
    hconc => p => hp =>
      Index.absurd(Range.InRange(Structural.ChildFiber<6n,Index.At(3n),Source.core(),Candidate.normalized_config(),Source.c4(),p>,
        Index.At(3n),Structural.child_fiber_key(6n,Index.At(3n),Source.core(),Candidate.normalized_config(),Source.c4(),p),
        Core.group_at(6n,Source.core(),Source.c4())),Logic.false_true(Equal.sym(Bool,True{},False{},hconc))),
    hconc => p => hp =>
      Index.absurd(Range.InRange(Structural.ChildFiber<6n,Index.At(3n),Source.core(),Candidate.normalized_config(),Source.c5(),p>,
        Index.At(3n),Structural.child_fiber_key(6n,Index.At(3n),Source.core(),Candidate.normalized_config(),Source.c5(),p),
        Core.group_at(6n,Source.core(),Source.c5())),Logic.false_true(Equal.sym(Bool,True{},False{},hconc))))

def norm_groups(+d: Index.At(6n),
    hconc: {Core.row_abstract(6n,Source.core(),d) == False{} : Bool},
    +p: Index.At(3n),
    hp: Structural.InHead(6n,Index.At(3n),Candidate.normalized_config(),d,p)) ->
    Range.InRange(Structural.ChildFiber<6n,Index.At(3n),Source.core(),Candidate.normalized_config(),d,p>,
      Index.At(3n),Structural.child_fiber_key(6n,Index.At(3n),Source.core(),Candidate.normalized_config(),d,p),
      Core.group_at(6n,Source.core(),d)):
  norm_groups_slot(d)(hconc,p,hp)

def pack_global_conditions(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    ro: Structural.Rooted(n,U,m,s),
    ab: Structural.Abstracts(n,U,m,s),
    gr: Structural.Groups(n,U,m,s),
    dd: Structural.DeclarationDisjoint(n,U,m,s)) ->
    Bridge.GlobalConditions(n,U,m,s):
  (ro,(ab,(gr,dd)))

def norm_global_conditions() ->
    Bridge.GlobalConditions(6n,Index.At(3n),Source.core(),Candidate.normalized_config()):
  pack_global_conditions(6n,Index.At(3n),Source.core(),Candidate.normalized_config(),
    rooted_true(),abstracts_true(),norm_groups,disjoint_true())

def normalized_satisfies() ->
    Structural.StructuralSatisfies<6n,Index.At(3n),Source.core(),Candidate.normalized_config()>:
  Normalization.normalize_satisfies(
    6n,Index.At(3n),Source.core(),Source.core_wf(),Source.core_supported(),
    span_graph(),Candidate.span_table(),Candidate.o_root(),span_table_aligned(),
    norm_global_conditions(),
    span_adm_copies(941n),
    span_batch_table_inputs(),
    span_batch_table_inputs(),
    local_is_model_copies(63n,True{}),
    span_inverse_witnesses_copies(16n))
