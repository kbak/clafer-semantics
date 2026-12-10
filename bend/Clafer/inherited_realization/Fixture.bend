import Base
import ./Core.bend as Core
import ./Views.bend as Views
import ./Local.bend as Local
import ./Compatibility.bend as Compatibility
import ./Source.bend as Source
import ./Candidate.bend as Candidate
import ../structural_semantics/Core.bend as EffCore
import ../structural_semantics/Structural.bend as Structural
import ../structural_semantics/AbstractMultiplicity.bend as AbstractMultiplicity
import ../structural_semantics/Interpret.bend as Interpret
import ../structural_semantics/Bridge.bend as Bridge
import ../compile_groups/Support.bend as GroupSupport
import ../syntax/Data.bend as Syntax
import ../syntax/Defaults.bend as Defaults
import ../shape/Roles.bend as ShapeRoles
import ../mcs_family/Reference.bend as FamilyRef
import ../mcs_family/Family.bend as Family
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/inclusion/Ambient.bend as Ambient
import ../../DPGraph/admitted/Pair.bend as Pair
import ../../DPGraph/admitted/Span.bend as Ends
import ../../DPGraph/isomorphism/Iso.bend as Iso
import ../../DPGraph/multiplicity/Batch.bend as Batch
import ../../DPGraph/multiplicity/BatchedIso.bend as BatchedIso
import ../../DPGraph/multiplicity/Embedding.bend as Embedding
import ../../DPGraph/multiplicity/Finite.bend as Finite
import ../../DPGraph/multiplicity/Range.bend as Range
import ../../DPGraph/navigation/FiniteOrder.bend as Order
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/support/Core.bend as Key

# Kernel-checked positive & negative witnesses for #379
# (req~clafer-inherited-realization~1), mirroring
# Clafer.BendInheritedRealizationExamples across:
# 1. Main 5-decl Selected AST (options/size/small + display : options) over Index.At(4n).
# 2. Guarded 3-decl AST (Supported + Selected compatibility) over Index.At(2n).
# 3. Explicit abstract leaf 2-decl AST (explicit_leaf_empty rejection) over Index.At(2n).

# ============================================================================
# Section 1: Polymorphic Member, Vertex, Pair, Range & Family Helpers
# ============================================================================

def with_member_poly(-U: Data, +v: Vertex.Code<U>, +u: U, -R: Type,
    mem: Structural.Member<U,v,u>,
    k: @+elem: Vertex.Carrier(U,v) ->
       Ambient.Equal(Vertex.Carrier(U,v),U,U,Vertex.embedding(U,v),Fn.identity(U),elem,u) -> R) -> R:
  match mem:
    case Structural.Member{elem,owned}: k(elem,owned)

def with_pair_type(-A: Type, -B: Type, -R: Type, p: A & B, k: A -> B -> R) -> R:
  match p:
    case (a,b): k(a,b)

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

def none_some_absurd(-A: Data, -R: Type, -a: A,
    h: {None{} == Some{a} : Maybe<&2,A>}) -> R:
  Index.absurd(R,
    Logic.false_true(Equal.cong(Maybe<&2,A>,Bool,FamilyRef.present(A),None{},Some{a},h)))

def some_none_absurd(-A: Data, -R: Type, -a: A,
    h: {Some{a} == None{} : Maybe<&2,A>}) -> R:
  Index.absurd(R,
    Logic.false_true(Equal.sym(Bool,True{},False{},
      Equal.cong(Maybe<&2,A>,Bool,FamilyRef.present(A),Some{a},None{},h))))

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

def contains_fiber_mem(-n: Nat, -U: Data, -s: Structural.Configuration<n,U>, -d: Index.At(n), -p: U,
    +w: Structural.ContainsFiber<n,U,s,d,p>) ->
    Structural.InContains(n,U,s,d,p,Structural.contains_fiber_obj(n,U,s,d,p,w)):
  match w:
    case Structural.ContainsFiber{obj,mem}: mem

# Point BatchedIso helpers for Range.InRange (empty and singleton fibers).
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

def le_1_0_absurd(c: Order.LE(1n,0n) & Order.LE(0n,1n)) -> Empty:
  match c:
    case (hlo,hhi): hlo

def empty_one_absurd(-H: Data, -I: Data, +fi: Fn.Code<H,I>,
    absurd_h1: @+x: H -> Empty, absurd_h2: @+x: H -> Empty,
    bounds: Range.InRange(H,I,fi,Defaults.one())) -> Empty:
  le_1_0_absurd(
    AbstractMultiplicity.fin_in_range_to(Defaults.one(),0n,
      Range.iso_forward(Unit,Unit,H,Index.At(0n),I,Index.At(0n),
        Embedding.point(H),Embedding.point(Index.At(0n)),fi,Fn.identity(Index.At(0n)),Defaults.one(),
        empty_point_iso(H,I,fi,absurd_h1),
        empty_point_iso(H,I,fi,absurd_h2),bounds)))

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

# Polymorphic GroupSupport helpers (never scrutinizing concrete core_family indices).
def super_none_some_absurd(-C: Data, +fam: Family.Code<C>, +q: C, +nxt: C,
    hnone: Family.SuperAt(C,fam,q,None{}), hsome: Family.SuperAt(C,fam,q,Some{nxt})) -> Empty:
  match fam:
    case Family.Code{root,Fn.Code{row}}:
      Logic.false_true(
        Equal.cong(Maybe<&2,C>,Bool,FamilyRef.present(C),None{},Some{nxt},
          Equal.trans(Maybe<&2,C>,None{},Family.super(C,row(q)),Some{nxt},
            Equal.sym(Maybe<&2,C>,Family.super(C,row(q)),None{},hnone),hsome)))

def no_super_chain_eq_gen(-C: Data, +fam: Family.Code<C>, +q: C,
    +hnone: Family.SuperAt(C,fam,q,None{}),
    +ch: GroupSupport.SuperChain<C,fam>,
    hs: {GroupSupport.chain_start(C,fam,ch) == q : C}) ->
    {GroupSupport.chain_end(C,fam,ch) == q : C}:
  match ch:
    case GroupSupport.ChainEnd{node}: hs
    case GroupSupport.ChainTail{prev,nxt,edge}:
      +prev: GroupSupport.SuperChain<C,fam> = prev
      +he: {GroupSupport.chain_end(C,fam,prev) == q : C} =
        no_super_chain_eq_gen(C,fam,q,hnone,prev,hs)
      +edge_q: Family.SuperAt(C,fam,q,Some{nxt}) =
        %he : Family.SuperAt(C,fam,_,Some{nxt})
        edge
      Index.absurd({nxt == q : C},super_none_some_absurd(C,fam,q,nxt,hnone,edge_q))

def no_super_anc_eq_gen(-C: Data, +fam: Family.Code<C>, +q: C, +a: C,
    +hnone: Family.SuperAt(C,fam,q,None{}),
    anc: GroupSupport.Ancestor<C,fam,q,a>) -> {a == q : C}:
  match anc:
    case GroupSupport.Ancestor{ch,hs,he}:
      Equal.trans(C,a,GroupSupport.chain_end(C,fam,ch),q,
        Equal.sym(C,GroupSupport.chain_end(C,fam,ch),a,he),
        no_super_chain_eq_gen(C,fam,q,hnone,ch,hs))

def cof_anc_decl(+n: Nat, -U: Data, -fam: Family.Code<Index.At(n)>,
    -s: Structural.Configuration<n,U>, -p: Index.At(n), -x: U,
    w: GroupSupport.ChildObjectsFiber<n,U,fam,s,p,x>) -> Index.At(n):
  match w:
    case GroupSupport.ChildObjectWitness{a,ha,c,hc,obj,mem}: a

def cof_anc_path(+n: Nat, -U: Data, -fam: Family.Code<Index.At(n)>,
    -s: Structural.Configuration<n,U>, -p: Index.At(n), -x: U,
    +w: GroupSupport.ChildObjectsFiber<n,U,fam,s,p,x>) ->
    GroupSupport.Ancestor<Index.At(n),fam,p,cof_anc_decl(n,U,fam,s,p,x,w)>:
  match w:
    case GroupSupport.ChildObjectWitness{a,ha,c,hc,obj,mem}: ha

def cof_child_decl(+n: Nat, -U: Data, -fam: Family.Code<Index.At(n)>,
    -s: Structural.Configuration<n,U>, -p: Index.At(n), -x: U,
    w: GroupSupport.ChildObjectsFiber<n,U,fam,s,p,x>) -> Index.At(n):
  match w:
    case GroupSupport.ChildObjectWitness{a,ha,c,hc,obj,mem}: c

def cof_parent_eq(+n: Nat, -U: Data, -fam: Family.Code<Index.At(n)>,
    -s: Structural.Configuration<n,U>, -p: Index.At(n), -x: U,
    +w: GroupSupport.ChildObjectsFiber<n,U,fam,s,p,x>) ->
    Family.ParentAt(Index.At(n),fam,cof_child_decl(n,U,fam,s,p,x,w),Some{cof_anc_decl(n,U,fam,s,p,x,w)}):
  match w:
    case GroupSupport.ChildObjectWitness{a,ha,c,hc,obj,mem}: hc

def cof_mem(+n: Nat, -U: Data, -fam: Family.Code<Index.At(n)>,
    -s: Structural.Configuration<n,U>, -p: Index.At(n), -x: U,
    +w: GroupSupport.ChildObjectsFiber<n,U,fam,s,p,x>) ->
    Structural.InContains(n,U,s,cof_child_decl(n,U,fam,s,p,x,w),x,GroupSupport.child_objects_obj(n,U,fam,s,p,x,w)):
  match w:
    case GroupSupport.ChildObjectWitness{a,ha,c,hc,obj,mem}: mem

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
# Section 2: Main 5-Declaration Selected Core & Candidate Proofs
# ============================================================================

def main_core() -> Core.Core<5n>:
  Core.of_ast(Source.ast(),Source.d_sing())

def main_sel_exp_ok(+d: Index.At(5n),
    hd: {Core.explicit_abstract_at(5n,main_core(),d) == True{} : Bool}) ->
    ({EffCore.row_abstract(5n,Source.core(),d) == True{} : Bool} &
     {EffCore.row_parent(5n,Source.core(),d) == None{} : Maybe<&2,Index.At(5n)>}):
  match d:
    case Index.ZeroIndex{}:
      Index.absurd({EffCore.row_abstract(5n,Source.core(),Source.d_sing()) == True{} : Bool} &
        {EffCore.row_parent(5n,Source.core(),Source.d_sing()) == None{} : Maybe<&2,Index.At(5n)>},Logic.false_true(hd))
    case Index.NextIndex{Index.ZeroIndex{}}:
      Index.absurd({EffCore.row_abstract(5n,Source.core(),Source.d_disp()) == True{} : Bool} &
        {EffCore.row_parent(5n,Source.core(),Source.d_disp()) == None{} : Maybe<&2,Index.At(5n)>},Logic.false_true(hd))
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      ({==},{==})
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      Index.absurd({EffCore.row_abstract(5n,Source.core(),Source.d_sz()) == True{} : Bool} &
        {EffCore.row_parent(5n,Source.core(),Source.d_sz()) == None{} : Maybe<&2,Index.At(5n)>},Logic.false_true(hd))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}:
      Index.absurd({EffCore.row_abstract(5n,Source.core(),Source.d_sm()) == True{} : Bool} &
        {EffCore.row_parent(5n,Source.core(),Source.d_sm()) == None{} : Maybe<&2,Index.At(5n)>},Logic.false_true(hd))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}:
      Index.absurd({EffCore.row_abstract(5n,Source.core(),Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}) == True{} : Bool} &
        {EffCore.row_parent(5n,Source.core(),Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}) == None{} : Maybe<&2,Index.At(5n)>},emp)

def main_sel_par_none_exp(+d: Index.At(5n),
    hp: {EffCore.row_parent(5n,Source.core(),d) == None{} : Maybe<&2,Index.At(5n)>},
    ha: {EffCore.row_abstract(5n,Source.core(),d) == True{} : Bool}) ->
    {Core.explicit_abstract_at(5n,main_core(),d) == True{} : Bool}:
  match d:
    case Index.ZeroIndex{}: Index.absurd({False{} == True{} : Bool},Logic.false_true(ha))
    case Index.NextIndex{Index.ZeroIndex{}}: Index.absurd({False{} == True{} : Bool},Logic.false_true(ha))
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}: {==}
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      some_none_absurd(Index.At(5n),{False{} == True{} : Bool},Source.d_opt(),hp)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}:
      some_none_absurd(Index.At(5n),{False{} == True{} : Bool},Source.d_sz(),hp)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}:
      Index.absurd({Core.explicit_abstract_at(5n,main_core(),Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}) == True{} : Bool},emp)

def main_sel_sup_ok(+d: Index.At(5n), +c: Index.At(5n),
    hs: {EffCore.row_super(5n,Source.core(),d) == Some{c} : Maybe<&2,Index.At(5n)>}) ->
    ({Core.explicit_abstract_at(5n,main_core(),c) == True{} : Bool} &
     {EffCore.row_ref(5n,Source.core(),c) == FamilyRef.Basic{} : FamilyRef.Reference<Index.At(5n)>}):
  match d:
    case Index.ZeroIndex{}:
      none_some_absurd(Index.At(5n),
        {Core.explicit_abstract_at(5n,main_core(),c) == True{} : Bool} &
        {EffCore.row_ref(5n,Source.core(),c) == FamilyRef.Basic{} : FamilyRef.Reference<Index.At(5n)>},c,hs)
    case Index.NextIndex{Index.ZeroIndex{}}:
      %Views.some_idx_inj(5n,Source.d_opt(),c,hs) :
        ({Core.explicit_abstract_at(5n,main_core(),_) == True{} : Bool} &
         {EffCore.row_ref(5n,Source.core(),_) == FamilyRef.Basic{} : FamilyRef.Reference<Index.At(5n)>})
      ({==},{==})
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      none_some_absurd(Index.At(5n),
        {Core.explicit_abstract_at(5n,main_core(),c) == True{} : Bool} &
        {EffCore.row_ref(5n,Source.core(),c) == FamilyRef.Basic{} : FamilyRef.Reference<Index.At(5n)>},c,hs)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      none_some_absurd(Index.At(5n),
        {Core.explicit_abstract_at(5n,main_core(),c) == True{} : Bool} &
        {EffCore.row_ref(5n,Source.core(),c) == FamilyRef.Basic{} : FamilyRef.Reference<Index.At(5n)>},c,hs)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}:
      none_some_absurd(Index.At(5n),
        {Core.explicit_abstract_at(5n,main_core(),c) == True{} : Bool} &
        {EffCore.row_ref(5n,Source.core(),c) == FamilyRef.Basic{} : FamilyRef.Reference<Index.At(5n)>},c,hs)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}:
      Index.absurd(
        {Core.explicit_abstract_at(5n,main_core(),c) == True{} : Bool} &
        {EffCore.row_ref(5n,Source.core(),c) == FamilyRef.Basic{} : FamilyRef.Reference<Index.At(5n)>},emp)

def main_sel_tgt_ok(+d: Index.At(5n), +t: Index.At(5n),
    ht: {EffCore.row_target(5n,Source.core(),d) == Some{t} : Maybe<&2,Index.At(5n)>}) ->
    {FamilyRef.present(Index.At(5n),EffCore.row_parent(5n,Source.core(),d)) == True{} : Bool}:
  match d:
    case Index.ZeroIndex{}:
      none_some_absurd(Index.At(5n),{FamilyRef.present(Index.At(5n),EffCore.row_parent(5n,Source.core(),Source.d_sing())) == True{} : Bool},t,ht)
    case Index.NextIndex{Index.ZeroIndex{}}:
      none_some_absurd(Index.At(5n),{FamilyRef.present(Index.At(5n),EffCore.row_parent(5n,Source.core(),Source.d_disp())) == True{} : Bool},t,ht)
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      none_some_absurd(Index.At(5n),{FamilyRef.present(Index.At(5n),EffCore.row_parent(5n,Source.core(),Source.d_opt())) == True{} : Bool},t,ht)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      none_some_absurd(Index.At(5n),{FamilyRef.present(Index.At(5n),EffCore.row_parent(5n,Source.core(),Source.d_sz())) == True{} : Bool},t,ht)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}:
      none_some_absurd(Index.At(5n),{FamilyRef.present(Index.At(5n),EffCore.row_parent(5n,Source.core(),Source.d_sm())) == True{} : Bool},t,ht)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}:
      Index.absurd({FamilyRef.present(Index.At(5n),EffCore.row_parent(5n,Source.core(),Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}})) == True{} : Bool},emp)

def main_sel_subrank(+d: Index.At(5n), +c: Index.At(5n),
    hd: {Core.explicit_abstract_at(5n,main_core(),d) == True{} : Bool},
    hs: {EffCore.row_super(5n,Source.core(),c) == Some{d} : Maybe<&2,Index.At(5n)>}) ->
    Order.LE(1n+Finite.get(Nat,5n,Source.rank_vec(),c),Finite.get(Nat,5n,Source.rank_vec(),d)):
  match c:
    case Index.ZeroIndex{}:
      none_some_absurd(Index.At(5n),Order.LE(1n+Finite.get(Nat,5n,Source.rank_vec(),Source.d_sing()),Finite.get(Nat,5n,Source.rank_vec(),d)),d,hs)
    case Index.NextIndex{Index.ZeroIndex{}}:
      %Views.some_idx_inj(5n,Source.d_opt(),d,hs) :
        Order.LE(1n+Finite.get(Nat,5n,Source.rank_vec(),Source.d_disp()),Finite.get(Nat,5n,Source.rank_vec(),_))
      Unit{}
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      none_some_absurd(Index.At(5n),Order.LE(1n+Finite.get(Nat,5n,Source.rank_vec(),Source.d_opt()),Finite.get(Nat,5n,Source.rank_vec(),d)),d,hs)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      none_some_absurd(Index.At(5n),Order.LE(1n+Finite.get(Nat,5n,Source.rank_vec(),Source.d_sz()),Finite.get(Nat,5n,Source.rank_vec(),d)),d,hs)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}:
      none_some_absurd(Index.At(5n),Order.LE(1n+Finite.get(Nat,5n,Source.rank_vec(),Source.d_sm()),Finite.get(Nat,5n,Source.rank_vec(),d)),d,hs)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}:
      Index.absurd(Order.LE(1n+Finite.get(Nat,5n,Source.rank_vec(),Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}),Finite.get(Nat,5n,Source.rank_vec(),d)),emp)

def main_sel_parentrank(+d: Index.At(5n), +p: Index.At(5n),
    hd: {Core.explicit_abstract_at(5n,main_core(),d) == False{} : Bool},
    hp: {EffCore.row_parent(5n,Source.core(),d) == Some{p} : Maybe<&2,Index.At(5n)>}) ->
    Order.LE(1n+Finite.get(Nat,5n,Source.rank_vec(),p),Finite.get(Nat,5n,Source.rank_vec(),d)):
  match d:
    case Index.ZeroIndex{}:
      none_some_absurd(Index.At(5n),Order.LE(1n+Finite.get(Nat,5n,Source.rank_vec(),p),Finite.get(Nat,5n,Source.rank_vec(),Source.d_sing())),p,hp)
    case Index.NextIndex{Index.ZeroIndex{}}:
      %Views.some_idx_inj(5n,Source.d_sing(),p,hp) :
        Order.LE(1n+Finite.get(Nat,5n,Source.rank_vec(),_),Finite.get(Nat,5n,Source.rank_vec(),Source.d_disp()))
      Unit{}
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      none_some_absurd(Index.At(5n),Order.LE(1n+Finite.get(Nat,5n,Source.rank_vec(),p),Finite.get(Nat,5n,Source.rank_vec(),Source.d_opt())),p,hp)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      %Views.some_idx_inj(5n,Source.d_opt(),p,hp) :
        Order.LE(1n+Finite.get(Nat,5n,Source.rank_vec(),_),Finite.get(Nat,5n,Source.rank_vec(),Source.d_sz()))
      Unit{}
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}:
      %Views.some_idx_inj(5n,Source.d_sz(),p,hp) :
        Order.LE(1n+Finite.get(Nat,5n,Source.rank_vec(),_),Finite.get(Nat,5n,Source.rank_vec(),Source.d_sm()))
      Unit{}
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}:
      Index.absurd(Order.LE(1n+Finite.get(Nat,5n,Source.rank_vec(),p),Finite.get(Nat,5n,Source.rank_vec(),Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}})),emp)

# [proof->req~clafer-inherited-realization~1]
def main_selected() -> Core.Selected(5n,main_core()):
  (main_sel_exp_ok,
   (main_sel_par_none_exp,
    (main_sel_sup_ok,
     (main_sel_tgt_ok,
      (Source.rank_vec(),(main_sel_subrank,main_sel_parentrank))))))

# Admitted, Typed, BatchContainsHeads & BatchDerefTargets for ALL +b: Bool.
def sm_head_valid(+b: Bool) -> Vertex.Valid(Index.At(4n),Candidate.sm_head(b)):
  match b:
    case True{}: singleton_vertex_valid(Index.At(4n),Candidate.o3())
    case False{}: empty_vertex_valid(Index.At(4n))

def main_admitted_at(+b: Bool, +d: Index.At(5n)) ->
    Vertex.Valid(Index.At(4n),Structural.head_at(5n,Index.At(4n),Candidate.config(b),d)):
  match d:
    case Index.ZeroIndex{}: singleton_vertex_valid(Index.At(4n),Candidate.o0())
    case Index.NextIndex{Index.ZeroIndex{}}: singleton_vertex_valid(Index.At(4n),Candidate.o1())
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}: singleton_vertex_valid(Index.At(4n),Candidate.o1())
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}: singleton_vertex_valid(Index.At(4n),Candidate.o2())
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}: sm_head_valid(b)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}:
      Index.absurd(Vertex.Valid(Index.At(4n),Structural.head_at(5n,Index.At(4n),Candidate.config(b),
        Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}})),emp)

def main_admitted(+b: Bool) -> Structural.Admitted(5n,Index.At(4n),Candidate.config(b)):
  d => main_admitted_at(b,d)

def main_admitted_copies(+k: Nat, +b: Bool) ->
    Structural.Copies(k,Structural.Admitted(5n,Index.At(4n),Candidate.config(b))):
  match k:
    case 0n: Unit{}
    case 1n+p: (main_admitted(b),main_admitted_copies(p,b))

def main_cast_in_head(+b: Bool, +d: Index.At(5n), -u1: Index.At(4n), -u2: Index.At(4n),
    eq: {u1 == u2 : Index.At(4n)},
    mem: Structural.InHead(5n,Index.At(4n),Candidate.config(b),d,u1)) ->
    Structural.InHead(5n,Index.At(4n),Candidate.config(b),d,u2):
  %eq : Structural.InHead(5n,Index.At(4n),Candidate.config(b),d,_)
  mem

def main_contains_typed_sm(+b: Bool, +p: Index.At(4n), +x: Index.At(4n),
    mem: Structural.InContains(5n,Index.At(4n),Candidate.config(b),Source.d_sm(),p,x)) ->
    (Structural.InHead(5n,Index.At(4n),Candidate.config(b),Source.d_sm(),x) &
     (&c: Index.At(5n) ->
       ({EffCore.row_parent(5n,Source.core(),Source.d_sm()) == Some{c} : Maybe<&2,Index.At(5n)>} &
        Structural.InHead(5n,Index.At(4n),Candidate.config(b),c,p)))):
  match b:
    case False{}:
      empty_member_absurd(Pair.LinkPair<Index.At(4n),Index.At(4n)>,
        Structural.InHead(5n,Index.At(4n),Candidate.config(False{}),Source.d_sm(),x) &
        (&c: Index.At(5n) -> ({EffCore.row_parent(5n,Source.core(),Source.d_sm()) == Some{c} : Maybe<&2,Index.At(5n)>} &
          Structural.InHead(5n,Index.At(4n),Candidate.config(False{}),c,p))),
        Pair.LinkPair{p,x},mem)
    case True{}:
      with_pair_type(
        {Candidate.o2() == p : Index.At(4n)},
        {Candidate.o3() == x : Index.At(4n)},
        Structural.InHead(5n,Index.At(4n),Candidate.config(True{}),Source.d_sm(),x) &
        (&c: Index.At(5n) -> ({EffCore.row_parent(5n,Source.core(),Source.d_sm()) == Some{c} : Maybe<&2,Index.At(5n)>} &
          Structural.InHead(5n,Index.At(4n),Candidate.config(True{}),c,p))),
        singleton_pair_member_eqs(Index.At(4n),Index.At(4n),Candidate.o2(),Candidate.o3(),p,x,mem),
        ep => ex =>
          (main_cast_in_head(True{},Source.d_sm(),Candidate.o3(),x,ex,singleton_member(Index.At(4n),Candidate.o3())),
           (Source.d_sz(),({==},
             main_cast_in_head(True{},Source.d_sz(),Candidate.o2(),p,ep,singleton_member(Index.At(4n),Candidate.o2()))))))

def main_contains_typed_at(+b: Bool, +d: Index.At(5n), +p: Index.At(4n), +x: Index.At(4n),
    mem: Structural.InContains(5n,Index.At(4n),Candidate.config(b),d,p,x)) ->
    (Structural.InHead(5n,Index.At(4n),Candidate.config(b),d,x) &
     (&c: Index.At(5n) ->
       ({EffCore.row_parent(5n,Source.core(),d) == Some{c} : Maybe<&2,Index.At(5n)>} &
        Structural.InHead(5n,Index.At(4n),Candidate.config(b),c,p)))):
  match d:
    case Index.ZeroIndex{}:
      empty_member_absurd(Pair.LinkPair<Index.At(4n),Index.At(4n)>,
        Structural.InHead(5n,Index.At(4n),Candidate.config(b),Source.d_sing(),x) &
        (&c: Index.At(5n) -> ({EffCore.row_parent(5n,Source.core(),Source.d_sing()) == Some{c} : Maybe<&2,Index.At(5n)>} &
          Structural.InHead(5n,Index.At(4n),Candidate.config(b),c,p))),
        Pair.LinkPair{p,x},mem)
    case Index.NextIndex{Index.ZeroIndex{}}:
      with_pair_type(
        {Candidate.o0() == p : Index.At(4n)},
        {Candidate.o1() == x : Index.At(4n)},
        Structural.InHead(5n,Index.At(4n),Candidate.config(b),Source.d_disp(),x) &
        (&c: Index.At(5n) -> ({EffCore.row_parent(5n,Source.core(),Source.d_disp()) == Some{c} : Maybe<&2,Index.At(5n)>} &
          Structural.InHead(5n,Index.At(4n),Candidate.config(b),c,p))),
        singleton_pair_member_eqs(Index.At(4n),Index.At(4n),Candidate.o0(),Candidate.o1(),p,x,mem),
        ep => ex =>
          (main_cast_in_head(b,Source.d_disp(),Candidate.o1(),x,ex,singleton_member(Index.At(4n),Candidate.o1())),
           (Source.d_sing(),({==},
             main_cast_in_head(b,Source.d_sing(),Candidate.o0(),p,ep,singleton_member(Index.At(4n),Candidate.o0()))))))
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      empty_member_absurd(Pair.LinkPair<Index.At(4n),Index.At(4n)>,
        Structural.InHead(5n,Index.At(4n),Candidate.config(b),Source.d_opt(),x) &
        (&c: Index.At(5n) -> ({EffCore.row_parent(5n,Source.core(),Source.d_opt()) == Some{c} : Maybe<&2,Index.At(5n)>} &
          Structural.InHead(5n,Index.At(4n),Candidate.config(b),c,p))),
        Pair.LinkPair{p,x},mem)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      with_pair_type(
        {Candidate.o1() == p : Index.At(4n)},
        {Candidate.o2() == x : Index.At(4n)},
        Structural.InHead(5n,Index.At(4n),Candidate.config(b),Source.d_sz(),x) &
        (&c: Index.At(5n) -> ({EffCore.row_parent(5n,Source.core(),Source.d_sz()) == Some{c} : Maybe<&2,Index.At(5n)>} &
          Structural.InHead(5n,Index.At(4n),Candidate.config(b),c,p))),
        singleton_pair_member_eqs(Index.At(4n),Index.At(4n),Candidate.o1(),Candidate.o2(),p,x,mem),
        ep => ex =>
          (main_cast_in_head(b,Source.d_sz(),Candidate.o2(),x,ex,singleton_member(Index.At(4n),Candidate.o2())),
           (Source.d_opt(),({==},
             main_cast_in_head(b,Source.d_opt(),Candidate.o1(),p,ep,singleton_member(Index.At(4n),Candidate.o1()))))))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}:
      main_contains_typed_sm(b,p,x,mem)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}:
      Index.absurd(
        Structural.InHead(5n,Index.At(4n),Candidate.config(b),
          Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}},x) &
        (&c: Index.At(5n) -> ({EffCore.row_parent(5n,Source.core(),
          Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}) == Some{c} : Maybe<&2,Index.At(5n)>} &
          Structural.InHead(5n,Index.At(4n),Candidate.config(b),c,p))),emp)

def main_deref_typed_at(+b: Bool, +d: Index.At(5n), +x: Index.At(4n), +t: Index.At(4n),
    mem: Structural.InDeref(5n,Index.At(4n),Candidate.config(b),d,x,t)) ->
    (Structural.InHead(5n,Index.At(4n),Candidate.config(b),d,x) &
     (&c: Index.At(5n) ->
       ({EffCore.row_target(5n,Source.core(),d) == Some{c} : Maybe<&2,Index.At(5n)>} &
        Structural.InHead(5n,Index.At(4n),Candidate.config(b),c,t)))):
  match d:
    case Index.ZeroIndex{}:
      empty_member_absurd(Pair.LinkPair<Index.At(4n),Index.At(4n)>,
        Structural.InHead(5n,Index.At(4n),Candidate.config(b),Source.d_sing(),x) &
        (&c: Index.At(5n) -> ({EffCore.row_target(5n,Source.core(),Source.d_sing()) == Some{c} : Maybe<&2,Index.At(5n)>} &
          Structural.InHead(5n,Index.At(4n),Candidate.config(b),c,t))),Pair.LinkPair{x,t},mem)
    case Index.NextIndex{Index.ZeroIndex{}}:
      empty_member_absurd(Pair.LinkPair<Index.At(4n),Index.At(4n)>,
        Structural.InHead(5n,Index.At(4n),Candidate.config(b),Source.d_disp(),x) &
        (&c: Index.At(5n) -> ({EffCore.row_target(5n,Source.core(),Source.d_disp()) == Some{c} : Maybe<&2,Index.At(5n)>} &
          Structural.InHead(5n,Index.At(4n),Candidate.config(b),c,t))),Pair.LinkPair{x,t},mem)
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      empty_member_absurd(Pair.LinkPair<Index.At(4n),Index.At(4n)>,
        Structural.InHead(5n,Index.At(4n),Candidate.config(b),Source.d_opt(),x) &
        (&c: Index.At(5n) -> ({EffCore.row_target(5n,Source.core(),Source.d_opt()) == Some{c} : Maybe<&2,Index.At(5n)>} &
          Structural.InHead(5n,Index.At(4n),Candidate.config(b),c,t))),Pair.LinkPair{x,t},mem)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      empty_member_absurd(Pair.LinkPair<Index.At(4n),Index.At(4n)>,
        Structural.InHead(5n,Index.At(4n),Candidate.config(b),Source.d_sz(),x) &
        (&c: Index.At(5n) -> ({EffCore.row_target(5n,Source.core(),Source.d_sz()) == Some{c} : Maybe<&2,Index.At(5n)>} &
          Structural.InHead(5n,Index.At(4n),Candidate.config(b),c,t))),Pair.LinkPair{x,t},mem)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}:
      empty_member_absurd(Pair.LinkPair<Index.At(4n),Index.At(4n)>,
        Structural.InHead(5n,Index.At(4n),Candidate.config(b),Source.d_sm(),x) &
        (&c: Index.At(5n) -> ({EffCore.row_target(5n,Source.core(),Source.d_sm()) == Some{c} : Maybe<&2,Index.At(5n)>} &
          Structural.InHead(5n,Index.At(4n),Candidate.config(b),c,t))),Pair.LinkPair{x,t},mem)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}:
      Index.absurd(
        Structural.InHead(5n,Index.At(4n),Candidate.config(b),
          Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}},x) &
        (&c: Index.At(5n) -> ({EffCore.row_target(5n,Source.core(),
          Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}) == Some{c} : Maybe<&2,Index.At(5n)>} &
          Structural.InHead(5n,Index.At(4n),Candidate.config(b),c,t))),emp)

def main_typed(+b: Bool) -> Structural.Typed(5n,Index.At(4n),Source.core(),Candidate.config(b)):
  (d => p => x => mem => main_contains_typed_at(b,d,p,x,mem),
   d => x => t => mem => main_deref_typed_at(b,d,x,t,mem))

def main_typed_copies(+k: Nat, +b: Bool) ->
    Structural.Copies(k,Structural.Typed(5n,Index.At(4n),Source.core(),Candidate.config(b))):
  match k:
    case 0n: Unit{}
    case 1n+p: (main_typed(b),main_typed_copies(p,b))

def main_cfib_in_head(+b: Bool, +d: Index.At(5n), +pu: Index.At(4n),
    +y: Structural.ContainsFiber<5n,Index.At(4n),Candidate.config(b),d,pu>) ->
    Structural.InHead(5n,Index.At(4n),Candidate.config(b),d,
      Structural.contains_fiber_obj(5n,Index.At(4n),Candidate.config(b),d,pu,y)):
  +xu: Index.At(4n) = Structural.contains_fiber_obj(5n,Index.At(4n),Candidate.config(b),d,pu,y)
  with_pair_type(
    Structural.InHead(5n,Index.At(4n),Candidate.config(b),d,xu),
    &c: Index.At(5n) -> ({EffCore.row_parent(5n,Source.core(),d) == Some{c} : Maybe<&2,Index.At(5n)>} &
      Structural.InHead(5n,Index.At(4n),Candidate.config(b),c,pu)),
    Structural.InHead(5n,Index.At(4n),Candidate.config(b),d,xu),
    main_contains_typed_at(b,d,pu,xu,contains_fiber_mem(5n,Index.At(4n),Candidate.config(b),d,pu,y)),
    hx => par => hx)

def main_contains_heads_vec(+b: Bool, +d: Index.At(5n), +pu: Index.At(4n), +len: Nat,
    +ys: Finite.Vec(Structural.ContainsFiber<5n,Index.At(4n),Candidate.config(b),d,pu>,len)) ->
    Interpret.ContainsHeadsVec(5n,Index.At(4n),Candidate.config(b),d,pu,len,ys):
  match len:
    case 0n: Unit{}
    case 1n+p:
      match ys:
        case Finite.Cell{y,yt}:
          Finite.Cell{main_cfib_in_head(b,d,pu,y),main_contains_heads_vec(b,d,pu,p,yt)}

def main_batch_contains_heads(+b: Bool) ->
    Interpret.BatchContainsHeads(5n,Index.At(4n),Candidate.config(b)):
  d => pu => len => ys => main_contains_heads_vec(b,d,pu,len,ys)

def main_batch_deref_targets_at(+b: Bool, +d: Index.At(5n), +t: Index.At(5n),
    htgt: {EffCore.row_target(5n,Source.core(),d) == Some{t} : Maybe<&2,Index.At(5n)>},
    +len: Nat, +xs: Finite.Vec(Index.At(4n),len),
    hxs: Interpret.HeadMembersVec(5n,Index.At(4n),Candidate.config(b),d,len,xs)) ->
    Interpret.DerefStepsVec(5n,Index.At(4n),Source.core(),Candidate.config(b),d,len,xs):
  match d:
    case Index.ZeroIndex{}:
      none_some_absurd(Index.At(5n),Interpret.DerefStepsVec(5n,Index.At(4n),Source.core(),Candidate.config(b),Source.d_sing(),len,xs),t,htgt)
    case Index.NextIndex{Index.ZeroIndex{}}:
      none_some_absurd(Index.At(5n),Interpret.DerefStepsVec(5n,Index.At(4n),Source.core(),Candidate.config(b),Source.d_disp(),len,xs),t,htgt)
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      none_some_absurd(Index.At(5n),Interpret.DerefStepsVec(5n,Index.At(4n),Source.core(),Candidate.config(b),Source.d_opt(),len,xs),t,htgt)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      none_some_absurd(Index.At(5n),Interpret.DerefStepsVec(5n,Index.At(4n),Source.core(),Candidate.config(b),Source.d_sz(),len,xs),t,htgt)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}:
      none_some_absurd(Index.At(5n),Interpret.DerefStepsVec(5n,Index.At(4n),Source.core(),Candidate.config(b),Source.d_sm(),len,xs),t,htgt)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}:
      Index.absurd(Interpret.DerefStepsVec(5n,Index.At(4n),Source.core(),Candidate.config(b),
        Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}},len,xs),emp)

def main_batch_deref_targets(+b: Bool) ->
    Interpret.BatchDerefTargets(5n,Index.At(4n),Source.core(),Candidate.config(b)):
  d => t => htgt => len => xs => hxs => main_batch_deref_targets_at(b,d,t,htgt,len,xs,hxs)

# LocalConditions for ALL +b: Bool.
def main_inherits_at(+b: Bool, +d: Index.At(5n), +c: Index.At(5n),
    hsup: {EffCore.row_super(5n,Source.core(),d) == Some{c} : Maybe<&2,Index.At(5n)>},
    +x: Index.At(4n), hx: Structural.InHead(5n,Index.At(4n),Candidate.config(b),d,x)) ->
    Structural.InHead(5n,Index.At(4n),Candidate.config(b),c,x):
  match d:
    case Index.ZeroIndex{}:
      none_some_absurd(Index.At(5n),Structural.InHead(5n,Index.At(4n),Candidate.config(b),c,x),c,hsup)
    case Index.NextIndex{Index.ZeroIndex{}}:
      %Views.some_idx_inj(5n,Source.d_opt(),c,hsup) :
        Structural.InHead(5n,Index.At(4n),Candidate.config(b),_,x)
      main_cast_in_head(b,Source.d_opt(),Candidate.o1(),x,
        singleton_member_eq(Index.At(4n),Candidate.o1(),x,hx),
        singleton_member(Index.At(4n),Candidate.o1()))
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      none_some_absurd(Index.At(5n),Structural.InHead(5n,Index.At(4n),Candidate.config(b),c,x),c,hsup)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      none_some_absurd(Index.At(5n),Structural.InHead(5n,Index.At(4n),Candidate.config(b),c,x),c,hsup)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}:
      none_some_absurd(Index.At(5n),Structural.InHead(5n,Index.At(4n),Candidate.config(b),c,x),c,hsup)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}:
      Index.absurd(Structural.InHead(5n,Index.At(4n),Candidate.config(b),c,x),emp)

def main_inherits(+b: Bool) -> Structural.Inherits(5n,Index.At(4n),Source.core(),Candidate.config(b)):
  d => c => hsup => x => hx => main_inherits_at(b,d,c,hsup,x,hx)

def main_parents_sm(+b: Bool, +x: Index.At(4n),
    hx: Structural.InHead(5n,Index.At(4n),Candidate.config(b),Source.d_sm(),x)) ->
    Structural.UniqueParent(5n,Index.At(4n),Candidate.config(b),Source.d_sm(),x):
  match b:
    case False{}:
      empty_member_absurd(Index.At(4n),Structural.UniqueParent(5n,Index.At(4n),Candidate.config(False{}),Source.d_sm(),x),x,hx)
    case True{}:
      unique_singleton_rel(Index.At(4n),Candidate.o2(),Candidate.o3(),x,
        singleton_member_eq(Index.At(4n),Candidate.o3(),x,hx))

def main_parents_at(+b: Bool, +d: Index.At(5n), +c: Index.At(5n),
    hpar: {EffCore.row_parent(5n,Source.core(),d) == Some{c} : Maybe<&2,Index.At(5n)>},
    +x: Index.At(4n), hx: Structural.InHead(5n,Index.At(4n),Candidate.config(b),d,x)) ->
    Structural.UniqueParent(5n,Index.At(4n),Candidate.config(b),d,x):
  match d:
    case Index.ZeroIndex{}:
      none_some_absurd(Index.At(5n),Structural.UniqueParent(5n,Index.At(4n),Candidate.config(b),Source.d_sing(),x),c,hpar)
    case Index.NextIndex{Index.ZeroIndex{}}:
      unique_singleton_rel(Index.At(4n),Candidate.o0(),Candidate.o1(),x,
        singleton_member_eq(Index.At(4n),Candidate.o1(),x,hx))
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      none_some_absurd(Index.At(5n),Structural.UniqueParent(5n,Index.At(4n),Candidate.config(b),Source.d_opt(),x),c,hpar)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      unique_singleton_rel(Index.At(4n),Candidate.o1(),Candidate.o2(),x,
        singleton_member_eq(Index.At(4n),Candidate.o2(),x,hx))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}:
      main_parents_sm(b,x,hx)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}:
      Index.absurd(Structural.UniqueParent(5n,Index.At(4n),Candidate.config(b),
        Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}},x),emp)

def main_parents(+b: Bool) -> Structural.Parents(5n,Index.At(4n),Source.core(),Candidate.config(b)):
  d => c => hpar => x => hx => main_parents_at(b,d,c,hpar,x,hx)

def main_references_at(+b: Bool, +d: Index.At(5n), +c: Index.At(5n),
    htgt: {EffCore.row_target(5n,Source.core(),d) == Some{c} : Maybe<&2,Index.At(5n)>},
    +x: Index.At(4n), hx: Structural.InHead(5n,Index.At(4n),Candidate.config(b),d,x)) ->
    Structural.UniqueDeref(5n,Index.At(4n),Candidate.config(b),d,x):
  match d:
    case Index.ZeroIndex{}:
      none_some_absurd(Index.At(5n),Structural.UniqueDeref(5n,Index.At(4n),Candidate.config(b),Source.d_sing(),x),c,htgt)
    case Index.NextIndex{Index.ZeroIndex{}}:
      none_some_absurd(Index.At(5n),Structural.UniqueDeref(5n,Index.At(4n),Candidate.config(b),Source.d_disp(),x),c,htgt)
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      none_some_absurd(Index.At(5n),Structural.UniqueDeref(5n,Index.At(4n),Candidate.config(b),Source.d_opt(),x),c,htgt)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      none_some_absurd(Index.At(5n),Structural.UniqueDeref(5n,Index.At(4n),Candidate.config(b),Source.d_sz(),x),c,htgt)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}:
      none_some_absurd(Index.At(5n),Structural.UniqueDeref(5n,Index.At(4n),Candidate.config(b),Source.d_sm(),x),c,htgt)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}:
      Index.absurd(Structural.UniqueDeref(5n,Index.At(4n),Candidate.config(b),
        Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}},x),emp)

def main_references(+b: Bool) -> Structural.References(5n,Index.At(4n),Source.core(),Candidate.config(b)):
  d => c => htgt => x => hx => main_references_at(b,d,c,htgt,x,hx)

def main_keys_at(+b: Bool, +d: Index.At(5n),
    hk: {FamilyRef.kind(Index.At(5n),EffCore.row_ref(5n,Source.core(),d)) == Syntax.ReferenceSet{} : Syntax.DeclKind},
    +x: Index.At(4n), +y: Index.At(4n),
    ant: Structural.KeyAntecedent(5n,Index.At(4n),Candidate.config(b),d,x,y)) -> {x == y : Index.At(4n)}:
  match d:
    case Index.ZeroIndex{}: basic_not_refset({x == y : Index.At(4n)},hk)
    case Index.NextIndex{Index.ZeroIndex{}}: basic_not_refset({x == y : Index.At(4n)},hk)
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}: basic_not_refset({x == y : Index.At(4n)},hk)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}: basic_not_refset({x == y : Index.At(4n)},hk)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}: basic_not_refset({x == y : Index.At(4n)},hk)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}:
      Index.absurd({x == y : Index.At(4n)},emp)

def main_keys(+b: Bool) -> Structural.Keys(5n,Index.At(4n),Source.core(),Candidate.config(b)):
  d => hk => x => y => ant => main_keys_at(b,d,hk,x,y,ant)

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

def main_mult_sm(+b: Bool, +p: Index.At(4n), ep: {Candidate.o2() == p : Index.At(4n)}) ->
    Range.InRange(Structural.ContainsFiber<5n,Index.At(4n),Candidate.config(b),Source.d_sm(),p>,
      Index.At(4n),Structural.contains_fiber_key(5n,Index.At(4n),Candidate.config(b),Source.d_sm(),p),
      Defaults.optional()):
  match b:
    case False{}:
      empty_in_range(
        Structural.ContainsFiber<5n,Index.At(4n),Candidate.config(False{}),Source.d_sm(),p>,
        Index.At(4n),
        Structural.contains_fiber_key(5n,Index.At(4n),Candidate.config(False{}),Source.d_sm(),p),
        Defaults.optional(),
        w => cfib_empty_absurd(5n,Index.At(4n),Candidate.config(False{}),Source.d_sm(),p,{==},w),
        w => cfib_empty_absurd(5n,Index.At(4n),Candidate.config(False{}),Source.d_sm(),p,{==},w),
        (Unit{},Unit{}))
    case True{}:
      singleton_in_range(
        Structural.ContainsFiber<5n,Index.At(4n),Candidate.config(True{}),Source.d_sm(),p>,
        Index.At(4n),
        Structural.contains_fiber_key(5n,Index.At(4n),Candidate.config(True{}),Source.d_sm(),p),
        Defaults.optional(),
        Structural.ContainsFiber{Candidate.o3(),
          (%ep : Structural.Member<Pair.LinkPair<Index.At(4n),Index.At(4n)>,Candidate.singleton_o_pair(Candidate.o2(),Candidate.o3()),Pair.LinkPair{_,Candidate.o3()}>
           singleton_member(Pair.LinkPair<Index.At(4n),Index.At(4n)>,Pair.LinkPair{Candidate.o2(),Candidate.o3()}))},
        Candidate.o3(),
        w => cfib_singleton_obj(5n,Index.At(4n),Candidate.config(True{}),Source.d_sm(),Candidate.o2(),Candidate.o3(),p,{==},w),
        w => cfib_singleton_obj(5n,Index.At(4n),Candidate.config(True{}),Source.d_sm(),Candidate.o2(),Candidate.o3(),p,{==},w),
        w => cfib_singleton_obj(5n,Index.At(4n),Candidate.config(True{}),Source.d_sm(),Candidate.o2(),Candidate.o3(),p,{==},w),
        w => cfib_singleton_obj(5n,Index.At(4n),Candidate.config(True{}),Source.d_sm(),Candidate.o2(),Candidate.o3(),p,{==},w),
        (Unit{},Unit{}))

def main_mult_at(+b: Bool, +d: Index.At(5n), +c: Index.At(5n),
    hpar: {EffCore.row_parent(5n,Source.core(),d) == Some{c} : Maybe<&2,Index.At(5n)>},
    +p: Index.At(4n), hp: Structural.InHead(5n,Index.At(4n),Candidate.config(b),c,p)) ->
    Range.InRange(Structural.ContainsFiber<5n,Index.At(4n),Candidate.config(b),d,p>,
      Index.At(4n),Structural.contains_fiber_key(5n,Index.At(4n),Candidate.config(b),d,p),
      EffCore.row_mult(5n,Source.core(),d)):
  match d:
    case Index.ZeroIndex{}:
      none_some_absurd(Index.At(5n),
        Range.InRange(Structural.ContainsFiber<5n,Index.At(4n),Candidate.config(b),Source.d_sing(),p>,
          Index.At(4n),Structural.contains_fiber_key(5n,Index.At(4n),Candidate.config(b),Source.d_sing(),p),
          EffCore.row_mult(5n,Source.core(),Source.d_sing())),c,hpar)
    case Index.NextIndex{Index.ZeroIndex{}}:
      +ep: {Candidate.o0() == p : Index.At(4n)} =
        singleton_member_eq(Index.At(4n),Candidate.o0(),p,
          (%Equal.sym(Index.At(5n),Source.d_sing(),c,Views.some_idx_inj(5n,Source.d_sing(),c,hpar)) :
             Structural.InHead(5n,Index.At(4n),Candidate.config(b),_,p)
           hp))
      singleton_in_range(
        Structural.ContainsFiber<5n,Index.At(4n),Candidate.config(b),Source.d_disp(),p>,
        Index.At(4n),
        Structural.contains_fiber_key(5n,Index.At(4n),Candidate.config(b),Source.d_disp(),p),
        Defaults.one(),
        Structural.ContainsFiber{Candidate.o1(),
          (%ep : Structural.Member<Pair.LinkPair<Index.At(4n),Index.At(4n)>,Candidate.singleton_o_pair(Candidate.o0(),Candidate.o1()),Pair.LinkPair{_,Candidate.o1()}>
           singleton_member(Pair.LinkPair<Index.At(4n),Index.At(4n)>,Pair.LinkPair{Candidate.o0(),Candidate.o1()}))},
        Candidate.o1(),
        w => cfib_singleton_obj(5n,Index.At(4n),Candidate.config(b),Source.d_disp(),Candidate.o0(),Candidate.o1(),p,{==},w),
        w => cfib_singleton_obj(5n,Index.At(4n),Candidate.config(b),Source.d_disp(),Candidate.o0(),Candidate.o1(),p,{==},w),
        w => cfib_singleton_obj(5n,Index.At(4n),Candidate.config(b),Source.d_disp(),Candidate.o0(),Candidate.o1(),p,{==},w),
        w => cfib_singleton_obj(5n,Index.At(4n),Candidate.config(b),Source.d_disp(),Candidate.o0(),Candidate.o1(),p,{==},w),
        (Unit{},Unit{}))
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      none_some_absurd(Index.At(5n),
        Range.InRange(Structural.ContainsFiber<5n,Index.At(4n),Candidate.config(b),Source.d_opt(),p>,
          Index.At(4n),Structural.contains_fiber_key(5n,Index.At(4n),Candidate.config(b),Source.d_opt(),p),
          EffCore.row_mult(5n,Source.core(),Source.d_opt())),c,hpar)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      +ep: {Candidate.o1() == p : Index.At(4n)} =
        singleton_member_eq(Index.At(4n),Candidate.o1(),p,
          (%Equal.sym(Index.At(5n),Source.d_opt(),c,Views.some_idx_inj(5n,Source.d_opt(),c,hpar)) :
             Structural.InHead(5n,Index.At(4n),Candidate.config(b),_,p)
           hp))
      singleton_in_range(
        Structural.ContainsFiber<5n,Index.At(4n),Candidate.config(b),Source.d_sz(),p>,
        Index.At(4n),
        Structural.contains_fiber_key(5n,Index.At(4n),Candidate.config(b),Source.d_sz(),p),
        Defaults.one(),
        Structural.ContainsFiber{Candidate.o2(),
          (%ep : Structural.Member<Pair.LinkPair<Index.At(4n),Index.At(4n)>,Candidate.singleton_o_pair(Candidate.o1(),Candidate.o2()),Pair.LinkPair{_,Candidate.o2()}>
           singleton_member(Pair.LinkPair<Index.At(4n),Index.At(4n)>,Pair.LinkPair{Candidate.o1(),Candidate.o2()}))},
        Candidate.o2(),
        w => cfib_singleton_obj(5n,Index.At(4n),Candidate.config(b),Source.d_sz(),Candidate.o1(),Candidate.o2(),p,{==},w),
        w => cfib_singleton_obj(5n,Index.At(4n),Candidate.config(b),Source.d_sz(),Candidate.o1(),Candidate.o2(),p,{==},w),
        w => cfib_singleton_obj(5n,Index.At(4n),Candidate.config(b),Source.d_sz(),Candidate.o1(),Candidate.o2(),p,{==},w),
        w => cfib_singleton_obj(5n,Index.At(4n),Candidate.config(b),Source.d_sz(),Candidate.o1(),Candidate.o2(),p,{==},w),
        (Unit{},Unit{}))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}:
      +ep: {Candidate.o2() == p : Index.At(4n)} =
        singleton_member_eq(Index.At(4n),Candidate.o2(),p,
          (%Equal.sym(Index.At(5n),Source.d_sz(),c,Views.some_idx_inj(5n,Source.d_sz(),c,hpar)) :
             Structural.InHead(5n,Index.At(4n),Candidate.config(b),_,p)
           hp))
      main_mult_sm(b,p,ep)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}:
      Index.absurd(
        Range.InRange(Structural.ContainsFiber<5n,Index.At(4n),Candidate.config(b),
          Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}},p>,
          Index.At(4n),Structural.contains_fiber_key(5n,Index.At(4n),Candidate.config(b),
            Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}},p),
          EffCore.row_mult(5n,Source.core(),
            Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}})),emp)

def main_multiplicities(+b: Bool) -> Structural.Multiplicities(5n,Index.At(4n),Source.core(),Candidate.config(b)):
  d => c => hpar => p => hp => main_mult_at(b,d,c,hpar,p,hp)

def main_local(+b: Bool) -> Bridge.LocalConditions(5n,Index.At(4n),Source.core(),Candidate.config(b)):
  (main_inherits(b),
   (main_parents(b),
    (main_references(b),
     (main_keys(b),
      main_multiplicities(b)))))

def main_local_copies(+k: Nat, +b: Bool) ->
    Structural.Copies(k,Bridge.LocalConditions(5n,Index.At(4n),Source.core(),Candidate.config(b))):
  match k:
    case 0n: Unit{}
    case 1n+p: (main_local(b),main_local_copies(p,b))

# LocalIsModel for ALL +b: Bool via Local.local_model.
def main_local_model(+b: Bool) ->
    Bridge.LocalIsModel(5n,Index.At(4n),Source.core(),
      Interpret.interpret_code(5n,Index.At(4n),Source.core(),Candidate.config(b))):
  Local.local_model(5n,Index.At(4n),main_core(),Candidate.config(b),
    main_selected(),
    main_typed_copies(3n,b),
    main_admitted_copies(13n,b),
    main_local_copies(4n,b),
    main_batch_contains_heads(b),
    main_batch_deref_targets(b),
    main_batch_deref_targets(b))

# Core.Abstracts for ALL +b: Bool.
def main_sub_of_opt_eq(+c: Index.At(5n),
    hsup: {EffCore.row_super(5n,Source.core(),c) == Some{Source.d_opt()} : Maybe<&2,Index.At(5n)>}) ->
    {c == Source.d_disp() : Index.At(5n)}:
  match c:
    case Index.ZeroIndex{}: none_some_absurd(Index.At(5n),{Source.d_sing() == Source.d_disp() : Index.At(5n)},Source.d_opt(),hsup)
    case Index.NextIndex{Index.ZeroIndex{}}: {==}
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      none_some_absurd(Index.At(5n),{Source.d_opt() == Source.d_disp() : Index.At(5n)},Source.d_opt(),hsup)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      none_some_absurd(Index.At(5n),{Source.d_sz() == Source.d_disp() : Index.At(5n)},Source.d_opt(),hsup)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}:
      none_some_absurd(Index.At(5n),{Source.d_sm() == Source.d_disp() : Index.At(5n)},Source.d_opt(),hsup)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}:
      Index.absurd({Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}} == Source.d_disp() : Index.At(5n)},emp)

def main_abstracts_at(+b: Bool, +d: Index.At(5n),
    hexp: {Core.explicit_abstract_at(5n,main_core(),d) == True{} : Bool}) ->
    (Structural.AbstractCoverAt(5n,Index.At(4n),Source.core(),Candidate.config(b),d) &
     Structural.AbstractDisjointAt(5n,Index.At(4n),Source.core(),Candidate.config(b),d)):
  match d:
    case Index.ZeroIndex{}:
      Index.absurd(Structural.AbstractCoverAt(5n,Index.At(4n),Source.core(),Candidate.config(b),Source.d_sing()) &
        Structural.AbstractDisjointAt(5n,Index.At(4n),Source.core(),Candidate.config(b),Source.d_sing()),Logic.false_true(hexp))
    case Index.NextIndex{Index.ZeroIndex{}}:
      Index.absurd(Structural.AbstractCoverAt(5n,Index.At(4n),Source.core(),Candidate.config(b),Source.d_disp()) &
        Structural.AbstractDisjointAt(5n,Index.At(4n),Source.core(),Candidate.config(b),Source.d_disp()),Logic.false_true(hexp))
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      (x => hx =>
         (Source.d_disp(),({==},
           main_cast_in_head(b,Source.d_disp(),Candidate.o1(),x,
             singleton_member_eq(Index.At(4n),Candidate.o1(),x,hx),
             singleton_member(Index.At(4n),Candidate.o1())))),
       c => e => hc => he => hne => x => hcx => hex =>
         hne(Equal.trans(Index.At(5n),c,Source.d_disp(),e,
           main_sub_of_opt_eq(c,hc),Equal.sym(Index.At(5n),e,Source.d_disp(),main_sub_of_opt_eq(e,he)))))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      Index.absurd(Structural.AbstractCoverAt(5n,Index.At(4n),Source.core(),Candidate.config(b),Source.d_sz()) &
        Structural.AbstractDisjointAt(5n,Index.At(4n),Source.core(),Candidate.config(b),Source.d_sz()),Logic.false_true(hexp))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}:
      Index.absurd(Structural.AbstractCoverAt(5n,Index.At(4n),Source.core(),Candidate.config(b),Source.d_sm()) &
        Structural.AbstractDisjointAt(5n,Index.At(4n),Source.core(),Candidate.config(b),Source.d_sm()),Logic.false_true(hexp))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}:
      Index.absurd(
        Structural.AbstractCoverAt(5n,Index.At(4n),Source.core(),Candidate.config(b),
          Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}) &
        Structural.AbstractDisjointAt(5n,Index.At(4n),Source.core(),Candidate.config(b),
          Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}),emp)

def main_abstracts(+b: Bool) -> Core.Abstracts(5n,Index.At(4n),main_core(),Candidate.config(b)):
  d => hexp => main_abstracts_at(b,d,hexp)

# DeclarationDisjoint for ALL +b: Bool.
def main_expected_obj(+d: Index.At(5n)) -> Index.At(4n):
  match d:
    case Index.ZeroIndex{}: Candidate.o0()
    case Index.NextIndex{Index.ZeroIndex{}}: Candidate.o1()
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}: Candidate.o1()
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}: Candidate.o2()
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}: Candidate.o3()
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}:
      Index.absurd(Index.At(4n),emp)

def main_sm_head_to_expected(+b: Bool, +x: Index.At(4n),
    hx: Structural.InHead(5n,Index.At(4n),Candidate.config(b),Source.d_sm(),x)) ->
    {Candidate.o3() == x : Index.At(4n)}:
  match b:
    case True{}: singleton_member_eq(Index.At(4n),Candidate.o3(),x,hx)
    case False{}: empty_member_absurd(Index.At(4n),{Candidate.o3() == x : Index.At(4n)},x,hx)

def main_head_to_expected(+b: Bool, +d: Index.At(5n), +x: Index.At(4n),
    hx: Structural.InHead(5n,Index.At(4n),Candidate.config(b),d,x)) ->
    {main_expected_obj(d) == x : Index.At(4n)}:
  match d:
    case Index.ZeroIndex{}: singleton_member_eq(Index.At(4n),Candidate.o0(),x,hx)
    case Index.NextIndex{Index.ZeroIndex{}}: singleton_member_eq(Index.At(4n),Candidate.o1(),x,hx)
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}: singleton_member_eq(Index.At(4n),Candidate.o1(),x,hx)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}: singleton_member_eq(Index.At(4n),Candidate.o2(),x,hx)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}: main_sm_head_to_expected(b,x,hx)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}:
      Index.absurd({main_expected_obj(Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}) == x : Index.At(4n)},emp)

def main_same_obj_comparable(+d: Index.At(5n), +e: Index.At(5n),
    hsame: {EffCore.idx_eq(4n,main_expected_obj(d),main_expected_obj(e)) == True{} : Bool}) ->
    {Bool.or(EffCore.decide_ancestor(5n,Source.core(),d,e),EffCore.decide_ancestor(5n,Source.core(),e,d)) == True{} : Bool}:
  match d:
    case Index.ZeroIndex{}:
      match e:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{Index.ZeroIndex{}}: Index.absurd({False{} == True{} : Bool},Logic.false_true(hsame))
        case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}: Index.absurd({False{} == True{} : Bool},Logic.false_true(hsame))
        case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}: Index.absurd({False{} == True{} : Bool},Logic.false_true(hsame))
        case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}: Index.absurd({False{} == True{} : Bool},Logic.false_true(hsame))
        case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp2}}}}}:
          Index.absurd({Bool.or(EffCore.decide_ancestor(5n,Source.core(),Source.d_sing(),Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp2}}}}}),EffCore.decide_ancestor(5n,Source.core(),Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp2}}}}},Source.d_sing())) == True{} : Bool},emp2)
    case Index.NextIndex{Index.ZeroIndex{}}:
      match e:
        case Index.ZeroIndex{}: Index.absurd({False{} == True{} : Bool},Logic.false_true(hsame))
        case Index.NextIndex{Index.ZeroIndex{}}: {==}
        case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}: {==}
        case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}: Index.absurd({False{} == True{} : Bool},Logic.false_true(hsame))
        case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}: Index.absurd({False{} == True{} : Bool},Logic.false_true(hsame))
        case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp2}}}}}:
          Index.absurd({Bool.or(EffCore.decide_ancestor(5n,Source.core(),Source.d_disp(),Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp2}}}}}),EffCore.decide_ancestor(5n,Source.core(),Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp2}}}}},Source.d_disp())) == True{} : Bool},emp2)
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      match e:
        case Index.ZeroIndex{}: Index.absurd({False{} == True{} : Bool},Logic.false_true(hsame))
        case Index.NextIndex{Index.ZeroIndex{}}: {==}
        case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}: {==}
        case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}: Index.absurd({False{} == True{} : Bool},Logic.false_true(hsame))
        case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}: Index.absurd({False{} == True{} : Bool},Logic.false_true(hsame))
        case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp2}}}}}:
          Index.absurd({Bool.or(EffCore.decide_ancestor(5n,Source.core(),Source.d_opt(),Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp2}}}}}),EffCore.decide_ancestor(5n,Source.core(),Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp2}}}}},Source.d_opt())) == True{} : Bool},emp2)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      match e:
        case Index.ZeroIndex{}: Index.absurd({False{} == True{} : Bool},Logic.false_true(hsame))
        case Index.NextIndex{Index.ZeroIndex{}}: Index.absurd({False{} == True{} : Bool},Logic.false_true(hsame))
        case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}: Index.absurd({False{} == True{} : Bool},Logic.false_true(hsame))
        case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}: {==}
        case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}: Index.absurd({False{} == True{} : Bool},Logic.false_true(hsame))
        case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp2}}}}}:
          Index.absurd({Bool.or(EffCore.decide_ancestor(5n,Source.core(),Source.d_sz(),Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp2}}}}}),EffCore.decide_ancestor(5n,Source.core(),Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp2}}}}},Source.d_sz())) == True{} : Bool},emp2)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}:
      match e:
        case Index.ZeroIndex{}: Index.absurd({False{} == True{} : Bool},Logic.false_true(hsame))
        case Index.NextIndex{Index.ZeroIndex{}}: Index.absurd({False{} == True{} : Bool},Logic.false_true(hsame))
        case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}: Index.absurd({False{} == True{} : Bool},Logic.false_true(hsame))
        case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}: Index.absurd({False{} == True{} : Bool},Logic.false_true(hsame))
        case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}: {==}
        case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp2}}}}}:
          Index.absurd({Bool.or(EffCore.decide_ancestor(5n,Source.core(),Source.d_sm(),Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp2}}}}}),EffCore.decide_ancestor(5n,Source.core(),Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp2}}}}},Source.d_sm())) == True{} : Bool},emp2)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp1}}}}}:
      Index.absurd({Bool.or(EffCore.decide_ancestor(5n,Source.core(),Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp1}}}}},e),EffCore.decide_ancestor(5n,Source.core(),e,Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp1}}}}})) == True{} : Bool},emp1)

def or_ancestors_sound(+n: Nat, +e: EffCore.Core<n>, +d1: Index.At(n), +d2: Index.At(n),
    sp: Either<&2,&2,{EffCore.decide_ancestor(n,e,d1,d2) == True{} : Bool},{EffCore.decide_ancestor(n,e,d2,d1) == True{} : Bool}>) ->
    Either<&2,&2,EffCore.Ancestor<n,e,d1,d2>,EffCore.Ancestor<n,e,d2,d1>>:
  match sp:
    case Inl{h12}: Inl{EffCore.ancestor_decide_sound(n,e,d1,d2,h12)}
    case Inr{h21}: Inr{EffCore.ancestor_decide_sound(n,e,d2,d1,h21)}

def main_disjoint(+b: Bool) -> Structural.DeclarationDisjoint(5n,Index.At(4n),Source.core(),Candidate.config(b)):
  d => e => x => hd => he =>
    or_ancestors_sound(5n,Source.core(),d,e,
      EffCore.or_split(
        EffCore.decide_ancestor(5n,Source.core(),d,e),
        EffCore.decide_ancestor(5n,Source.core(),e,d),
        main_same_obj_comparable(d,e,
          EffCore.idx_eq_complete(4n,main_expected_obj(d),main_expected_obj(e),
            Equal.trans(Index.At(4n),main_expected_obj(d),x,main_expected_obj(e),
              main_head_to_expected(b,d,x,hd),
              Equal.sym(Index.At(4n),main_expected_obj(e),x,main_head_to_expected(b,e,x,he)))))))

# Rooted, Groups, Satisfies, Reaches & View on config(True{}).
def main_true_root_not_in_nonroot(+d: Index.At(5n),
    hne: {d == Source.d_sing() : Index.At(5n)} -> Empty,
    mem: Structural.InHead(5n,Index.At(4n),Candidate.config(True{}),d,Candidate.o0())) -> Empty:
  match d:
    case Index.ZeroIndex{}: hne({==})
    case Index.NextIndex{Index.ZeroIndex{}}:
      idx_eq_absurd(4n,Candidate.o1(),Candidate.o0(),{==},singleton_member_eq(Index.At(4n),Candidate.o1(),Candidate.o0(),mem))
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      idx_eq_absurd(4n,Candidate.o1(),Candidate.o0(),{==},singleton_member_eq(Index.At(4n),Candidate.o1(),Candidate.o0(),mem))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      idx_eq_absurd(4n,Candidate.o2(),Candidate.o0(),{==},singleton_member_eq(Index.At(4n),Candidate.o2(),Candidate.o0(),mem))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}:
      idx_eq_absurd(4n,Candidate.o3(),Candidate.o0(),{==},singleton_member_eq(Index.At(4n),Candidate.o3(),Candidate.o0(),mem))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}:
      emp

def main_true_root_cover(+x: Index.At(4n)) ->
    Either<&1,&1,{x == Candidate.o0() : Index.At(4n)},
      &d: Index.At(5n) -> (({d == Source.d_sing() : Index.At(5n)} -> Empty) &
        Structural.InHead(5n,Index.At(4n),Candidate.config(True{}),d,x))>:
  match x:
    case Index.ZeroIndex{}: Inl{{==}}
    case Index.NextIndex{Index.ZeroIndex{}}:
      Inr{(Source.d_disp(),(eq => idx_eq_absurd(5n,Source.d_disp(),Source.d_sing(),{==},eq),singleton_member(Index.At(4n),Candidate.o1())))}
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      Inr{(Source.d_sz(),(eq => idx_eq_absurd(5n,Source.d_sz(),Source.d_sing(),{==},eq),singleton_member(Index.At(4n),Candidate.o2())))}
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      Inr{(Source.d_sm(),(eq => idx_eq_absurd(5n,Source.d_sm(),Source.d_sing(),{==},eq),singleton_member(Index.At(4n),Candidate.o3())))}
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}:
      Index.absurd(Either<&1,&1,{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}} == Candidate.o0() : Index.At(4n)},
        &d: Index.At(5n) -> (({d == Source.d_sing() : Index.At(5n)} -> Empty) &
          Structural.InHead(5n,Index.At(4n),Candidate.config(True{}),d,Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}))>,emp)

def main_true_rooted() -> Structural.Rooted(5n,Index.At(4n),Source.core(),Candidate.config(True{})):
  ((singleton_member(Index.At(4n),Candidate.o0()),
    x => hx => Equal.sym(Index.At(4n),Candidate.o0(),x,singleton_member_eq(Index.At(4n),Candidate.o0(),x,hx))),
   (d => hne => mem => main_true_root_not_in_nonroot(d,hne,mem),
    x => main_true_root_cover(x)))

# ChildObjectsFiber characterization at d_sz for config(True{}) and config(False{}).
def main_sz_child_decl_eq(+c: Index.At(5n),
    hpar: {EffCore.row_parent(5n,Source.core(),c) == Some{Source.d_sz()} : Maybe<&2,Index.At(5n)>}) ->
    {c == Source.d_sm() : Index.At(5n)}:
  match c:
    case Index.ZeroIndex{}:
      none_some_absurd(Index.At(5n),{Source.d_sing() == Source.d_sm() : Index.At(5n)},Source.d_sz(),hpar)
    case Index.NextIndex{Index.ZeroIndex{}}:
      Index.absurd({Source.d_disp() == Source.d_sm() : Index.At(5n)},
        idx_eq_absurd(5n,Source.d_sing(),Source.d_sz(),{==},Views.some_idx_inj(5n,Source.d_sing(),Source.d_sz(),hpar)))
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      none_some_absurd(Index.At(5n),{Source.d_opt() == Source.d_sm() : Index.At(5n)},Source.d_sz(),hpar)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      Index.absurd({Source.d_sz() == Source.d_sm() : Index.At(5n)},
        idx_eq_absurd(5n,Source.d_opt(),Source.d_sz(),{==},Views.some_idx_inj(5n,Source.d_opt(),Source.d_sz(),hpar)))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}: {==}
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}:
      Index.absurd({Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}} == Source.d_sm() : Index.At(5n)},emp)

def main_sz_child_mem_sm(+b: Bool, +p: Index.At(4n),
    +w: GroupSupport.ChildObjectsFiber<5n,Index.At(4n),EffCore.core_family(5n,Source.core()),Candidate.config(b),Source.d_sz(),p>) ->
    Structural.InContains(5n,Index.At(4n),Candidate.config(b),Source.d_sm(),p,
      GroupSupport.child_objects_obj(5n,Index.At(4n),EffCore.core_family(5n,Source.core()),Candidate.config(b),Source.d_sz(),p,w)):
  +fam: Family.Code<Index.At(5n)> = EffCore.core_family(5n,Source.core())
  +a: Index.At(5n) = cof_anc_decl(5n,Index.At(4n),fam,Candidate.config(b),Source.d_sz(),p,w)
  +c: Index.At(5n) = cof_child_decl(5n,Index.At(4n),fam,Candidate.config(b),Source.d_sz(),p,w)
  +obj: Index.At(4n) = GroupSupport.child_objects_obj(5n,Index.At(4n),fam,Candidate.config(b),Source.d_sz(),p,w)
  +ea: {a == Source.d_sz() : Index.At(5n)} =
    no_super_anc_eq_gen(Index.At(5n),fam,Source.d_sz(),a,{==},
      cof_anc_path(5n,Index.At(4n),fam,Candidate.config(b),Source.d_sz(),p,w))
  +hc_sz: {EffCore.row_parent(5n,Source.core(),c) == Some{Source.d_sz()} : Maybe<&2,Index.At(5n)>} =
    %ea : {EffCore.row_parent(5n,Source.core(),c) == Some{_} : Maybe<&2,Index.At(5n)>}
    cof_parent_eq(5n,Index.At(4n),fam,Candidate.config(b),Source.d_sz(),p,w)
  +ec: {c == Source.d_sm() : Index.At(5n)} = main_sz_child_decl_eq(c,hc_sz)
  %ec : Structural.InContains(5n,Index.At(4n),Candidate.config(b),_,p,obj)
  cof_mem(5n,Index.At(4n),fam,Candidate.config(b),Source.d_sz(),p,w)

def main_true_sz_child_obj(+p: Index.At(4n),
    +w: GroupSupport.ChildObjectsFiber<5n,Index.At(4n),EffCore.core_family(5n,Source.core()),Candidate.config(True{}),Source.d_sz(),p>) ->
    {Candidate.o3() == GroupSupport.child_objects_obj(5n,Index.At(4n),EffCore.core_family(5n,Source.core()),Candidate.config(True{}),Source.d_sz(),p,w) : Index.At(4n)}:
  +obj: Index.At(4n) = GroupSupport.child_objects_obj(5n,Index.At(4n),EffCore.core_family(5n,Source.core()),Candidate.config(True{}),Source.d_sz(),p,w)
  pair_eq_right(Index.At(4n),Index.At(4n),Candidate.o2(),Candidate.o3(),p,obj,
    singleton_member_eq(Pair.LinkPair<Index.At(4n),Index.At(4n)>,Pair.LinkPair{Candidate.o2(),Candidate.o3()},Pair.LinkPair{p,obj},
      main_sz_child_mem_sm(True{},p,w)))

def main_false_sz_child_absurd(+p: Index.At(4n),
    +w: GroupSupport.ChildObjectsFiber<5n,Index.At(4n),EffCore.core_family(5n,Source.core()),Candidate.config(False{}),Source.d_sz(),p>) -> Empty:
  +obj: Index.At(4n) = GroupSupport.child_objects_obj(5n,Index.At(4n),EffCore.core_family(5n,Source.core()),Candidate.config(False{}),Source.d_sz(),p,w)
  empty_member_absurd(Pair.LinkPair<Index.At(4n),Index.At(4n)>,Empty,Pair.LinkPair{p,obj},
    main_sz_child_mem_sm(False{},p,w))

def main_true_groups_at(+d: Index.At(5n),
    hexp: {Core.explicit_abstract_at(5n,main_core(),d) == False{} : Bool},
    +p: Index.At(4n), hp: Structural.InHead(5n,Index.At(4n),Candidate.config(True{}),d,p)) ->
    GroupSupport.GroupInRange(Index.At(5n),
      GroupSupport.ChildObjectsFiber<5n,Index.At(4n),EffCore.core_family(5n,Source.core()),Candidate.config(True{}),d,p>,
      Index.At(4n),EffCore.core_family(5n,Source.core()),d,
      GroupSupport.child_objects_key(5n,Index.At(4n),EffCore.core_family(5n,Source.core()),Candidate.config(True{}),d,p)):
  match d:
    case Index.ZeroIndex{}:
      GroupSupport.GroupRangeBox{
        Range.zero_unbounded(
          GroupSupport.ChildObjectsFiber<5n,Index.At(4n),EffCore.core_family(5n,Source.core()),Candidate.config(True{}),Source.d_sing(),p>,
          Index.At(4n),
          GroupSupport.child_objects_key(5n,Index.At(4n),EffCore.core_family(5n,Source.core()),Candidate.config(True{}),Source.d_sing(),p))}
    case Index.NextIndex{Index.ZeroIndex{}}:
      GroupSupport.GroupRangeBox{
        Range.zero_unbounded(
          GroupSupport.ChildObjectsFiber<5n,Index.At(4n),EffCore.core_family(5n,Source.core()),Candidate.config(True{}),Source.d_disp(),p>,
          Index.At(4n),
          GroupSupport.child_objects_key(5n,Index.At(4n),EffCore.core_family(5n,Source.core()),Candidate.config(True{}),Source.d_disp(),p))}
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      Index.absurd(
        GroupSupport.GroupInRange(Index.At(5n),
          GroupSupport.ChildObjectsFiber<5n,Index.At(4n),EffCore.core_family(5n,Source.core()),Candidate.config(True{}),Source.d_opt(),p>,
          Index.At(4n),EffCore.core_family(5n,Source.core()),Source.d_opt(),
          GroupSupport.child_objects_key(5n,Index.At(4n),EffCore.core_family(5n,Source.core()),Candidate.config(True{}),Source.d_opt(),p)),
        Logic.false_true(Equal.sym(Bool,True{},False{},hexp)))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      +ep: {Candidate.o2() == p : Index.At(4n)} = singleton_member_eq(Index.At(4n),Candidate.o2(),p,hp)
      +fam: Family.Code<Index.At(5n)> = EffCore.core_family(5n,Source.core())
      +w0: GroupSupport.ChildObjectsFiber<5n,Index.At(4n),fam,Candidate.config(True{}),Source.d_sz(),p> =
        GroupSupport.ChildObjectWitness{
          Source.d_sz(),
          GroupSupport.ancestor_refl(Index.At(5n),fam,Source.d_sz()),
          Source.d_sm(),
          {==},
          Candidate.o3(),
          (%ep : Structural.Member<Pair.LinkPair<Index.At(4n),Index.At(4n)>,Candidate.singleton_o_pair(Candidate.o2(),Candidate.o3()),Pair.LinkPair{_,Candidate.o3()}>
           singleton_member(Pair.LinkPair<Index.At(4n),Index.At(4n)>,Pair.LinkPair{Candidate.o2(),Candidate.o3()}))
        }
      GroupSupport.GroupRangeBox{
        singleton_in_range(
          GroupSupport.ChildObjectsFiber<5n,Index.At(4n),fam,Candidate.config(True{}),Source.d_sz(),p>,
          Index.At(4n),
          GroupSupport.child_objects_key(5n,Index.At(4n),fam,Candidate.config(True{}),Source.d_sz(),p),
          Defaults.one(),
          w0,Candidate.o3(),
          w => main_true_sz_child_obj(p,w),
          w => main_true_sz_child_obj(p,w),
          w => main_true_sz_child_obj(p,w),
          w => main_true_sz_child_obj(p,w),
          (Unit{},Unit{}))}
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}:
      GroupSupport.GroupRangeBox{
        Range.zero_unbounded(
          GroupSupport.ChildObjectsFiber<5n,Index.At(4n),EffCore.core_family(5n,Source.core()),Candidate.config(True{}),Source.d_sm(),p>,
          Index.At(4n),
          GroupSupport.child_objects_key(5n,Index.At(4n),EffCore.core_family(5n,Source.core()),Candidate.config(True{}),Source.d_sm(),p))}
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}:
      Index.absurd(
        GroupSupport.GroupInRange(Index.At(5n),
          GroupSupport.ChildObjectsFiber<5n,Index.At(4n),EffCore.core_family(5n,Source.core()),Candidate.config(True{}),
            Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}},p>,
          Index.At(4n),EffCore.core_family(5n,Source.core()),
            Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}},
          GroupSupport.child_objects_key(5n,Index.At(4n),EffCore.core_family(5n,Source.core()),Candidate.config(True{}),
            Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}},p)),emp)

def main_true_groups() -> Core.Groups(5n,Index.At(4n),main_core(),Candidate.config(True{})):
  d => hexp => p => hp => main_true_groups_at(d,hexp,p,hp)

# [proof->req~clafer-inherited-realization~1]
def main_true_satisfies() -> Core.Satisfies<5n,Index.At(4n),main_core(),Candidate.config(True{})>:
  Core.Satisfies{
    main_typed(True{}),
    main_true_rooted(),
    main_local(True{}),
    main_abstracts(True{}),
    main_true_groups(),
    main_disjoint(True{})
  }

# Grounded reachability of o3 via Core.reaches.
def main_explicit_cover_slot_true(+d: Index.At(5n)) ->
    Core.ExplicitCoverSlot(5n,Index.At(4n),main_core(),Candidate.config(True{}),d):
  hexp =>
    with_pair_type(
      Structural.AbstractCoverAt(5n,Index.At(4n),Source.core(),Candidate.config(True{}),d),
      Structural.AbstractDisjointAt(5n,Index.At(4n),Source.core(),Candidate.config(True{}),d),
      Structural.AbstractCoverAt(5n,Index.At(4n),Source.core(),Candidate.config(True{}),d),
      main_abstracts_at(True{},d,hexp),
      cov => disj => cov)

def main_explicit_cover_table_true() ->
    Core.ExplicitCoverTable(5n,Index.At(4n),main_core(),Candidate.config(True{})):
  (main_explicit_cover_slot_true(Source.d_sing()),
  (main_explicit_cover_slot_true(Source.d_disp()),
  (main_explicit_cover_slot_true(Source.d_opt()),
  (main_explicit_cover_slot_true(Source.d_sz()),
  (main_explicit_cover_slot_true(Source.d_sm()),Unit{})))))

def main_parent_step_at_true(+d: Index.At(5n), +p: Index.At(5n),
    hpar: {EffCore.row_parent(5n,Source.core(),d) == Some{p} : Maybe<&2,Index.At(5n)>},
    +x: Index.At(4n), hx: Structural.InHead(5n,Index.At(4n),Candidate.config(True{}),d,x)) ->
    (&y: Index.At(4n) -> (Structural.InContains(5n,Index.At(4n),Candidate.config(True{}),d,y,x) &
      Structural.InHead(5n,Index.At(4n),Candidate.config(True{}),p,y))):
  match d:
    case Index.ZeroIndex{}:
      none_some_absurd(Index.At(5n),
        &y: Index.At(4n) -> (Structural.InContains(5n,Index.At(4n),Candidate.config(True{}),Source.d_sing(),y,x) &
          Structural.InHead(5n,Index.At(4n),Candidate.config(True{}),p,y)),p,hpar)
    case Index.NextIndex{Index.ZeroIndex{}}:
      (Candidate.o0(),
       ((%singleton_member_eq(Index.At(4n),Candidate.o1(),x,hx) :
           Structural.Member<Pair.LinkPair<Index.At(4n),Index.At(4n)>,Candidate.singleton_o_pair(Candidate.o0(),Candidate.o1()),Pair.LinkPair{Candidate.o0(),_}>
         singleton_member(Pair.LinkPair<Index.At(4n),Index.At(4n)>,Pair.LinkPair{Candidate.o0(),Candidate.o1()})),
        (%Views.some_idx_inj(5n,Source.d_sing(),p,hpar) :
           Structural.InHead(5n,Index.At(4n),Candidate.config(True{}),_,Candidate.o0())
         singleton_member(Index.At(4n),Candidate.o0()))))
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      none_some_absurd(Index.At(5n),
        &y: Index.At(4n) -> (Structural.InContains(5n,Index.At(4n),Candidate.config(True{}),Source.d_opt(),y,x) &
          Structural.InHead(5n,Index.At(4n),Candidate.config(True{}),p,y)),p,hpar)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      (Candidate.o1(),
       ((%singleton_member_eq(Index.At(4n),Candidate.o2(),x,hx) :
           Structural.Member<Pair.LinkPair<Index.At(4n),Index.At(4n)>,Candidate.singleton_o_pair(Candidate.o1(),Candidate.o2()),Pair.LinkPair{Candidate.o1(),_}>
         singleton_member(Pair.LinkPair<Index.At(4n),Index.At(4n)>,Pair.LinkPair{Candidate.o1(),Candidate.o2()})),
        (%Views.some_idx_inj(5n,Source.d_opt(),p,hpar) :
           Structural.InHead(5n,Index.At(4n),Candidate.config(True{}),_,Candidate.o1())
         singleton_member(Index.At(4n),Candidate.o1()))))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}:
      (Candidate.o2(),
       ((%singleton_member_eq(Index.At(4n),Candidate.o3(),x,hx) :
           Structural.Member<Pair.LinkPair<Index.At(4n),Index.At(4n)>,Candidate.singleton_o_pair(Candidate.o2(),Candidate.o3()),Pair.LinkPair{Candidate.o2(),_}>
         singleton_member(Pair.LinkPair<Index.At(4n),Index.At(4n)>,Pair.LinkPair{Candidate.o2(),Candidate.o3()})),
        (%Views.some_idx_inj(5n,Source.d_sz(),p,hpar) :
           Structural.InHead(5n,Index.At(4n),Candidate.config(True{}),_,Candidate.o2())
         singleton_member(Index.At(4n),Candidate.o2()))))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}:
      Index.absurd(
        &y: Index.At(4n) -> (Structural.InContains(5n,Index.At(4n),Candidate.config(True{}),
          Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}},y,x) &
          Structural.InHead(5n,Index.At(4n),Candidate.config(True{}),p,y)),emp)

def main_parent_step_slot_true(+d: Index.At(5n)) ->
    Structural.ParentStepSlot(5n,Index.At(4n),Source.core(),Candidate.config(True{}),d):
  p => hpar => x => hx => main_parent_step_at_true(d,p,hpar,x,hx)

def main_parent_step_table_true() ->
    Structural.ParentStepTable(5n,Index.At(4n),Source.core(),Candidate.config(True{})):
  (main_parent_step_slot_true(Source.d_sing()),
  (main_parent_step_slot_true(Source.d_disp()),
  (main_parent_step_slot_true(Source.d_opt()),
  (main_parent_step_slot_true(Source.d_sz()),
  (main_parent_step_slot_true(Source.d_sm()),Unit{})))))

def main_true_reaches_o3() -> Structural.Reaches<5n,Index.At(4n),Candidate.config(True{}),Candidate.o3()>:
  Core.reaches(5n,Index.At(4n),main_core(),Source.core_wf(),main_selected(),
    Candidate.config(True{}),main_true_rooted(),
    main_explicit_cover_table_true(),main_parent_step_table_true(),Candidate.o3())

# Contextual view coverage of o2 in View(sz, disp) via Views.abstract_parent_cover.
def view_sz_disp_extract(
    wit: &q: Index.At(5n) ->
      ({EffCore.row_super(5n,Source.core(),q) == Some{Source.d_opt()} : Maybe<&2,Index.At(5n)>} &
       Views.View<5n,Index.At(4n),Candidate.config(True{}),Source.d_sz(),q,Candidate.o2()>)) ->
    Views.View<5n,Index.At(4n),Candidate.config(True{}),Source.d_sz(),Source.d_disp(),Candidate.o2()>:
  match wit:
    case (+q,(hsup,hview)):
      %main_sub_of_opt_eq(q,hsup) :
        Views.View<5n,Index.At(4n),Candidate.config(True{}),Source.d_sz(),_,Candidate.o2()>
      hview

# [proof->req~clafer-inherited-realization~1]
def main_true_view_sz_disp() ->
    Views.View<5n,Index.At(4n),Candidate.config(True{}),Source.d_sz(),Source.d_disp(),Candidate.o2()>:
  view_sz_disp_extract(
    Views.abstract_parent_cover(5n,Index.At(4n),main_core(),Candidate.config(True{}),
      main_typed(True{}),main_parents(True{}),main_abstracts(True{}),
      Source.d_sz(),Source.d_opt(),{==},{==},Candidate.o2(),
      singleton_member(Index.At(4n),Candidate.o2())))

# Negative witnesses on config(False{}): Groups and Satisfies rejected at d_sz (xor).
def main_false_groups_rejected(
    g: Core.Groups(5n,Index.At(4n),main_core(),Candidate.config(False{}))) -> Empty:
  +fam: Family.Code<Index.At(5n)> = EffCore.core_family(5n,Source.core())
  empty_one_absurd(
    GroupSupport.ChildObjectsFiber<5n,Index.At(4n),fam,Candidate.config(False{}),Source.d_sz(),Candidate.o2()>,
    Index.At(4n),
    GroupSupport.child_objects_key(5n,Index.At(4n),fam,Candidate.config(False{}),Source.d_sz(),Candidate.o2()),
    w => main_false_sz_child_absurd(Candidate.o2(),w),
    w => main_false_sz_child_absurd(Candidate.o2(),w),
    Compatibility.unwrap_group_range(
      Index.At(5n),
      GroupSupport.ChildObjectsFiber<5n,Index.At(4n),fam,Candidate.config(False{}),Source.d_sz(),Candidate.o2()>,
      Index.At(4n),EffCore.row_fn(5n,Source.core()),Source.d_sz(),
      GroupSupport.child_objects_key(5n,Index.At(4n),fam,Candidate.config(False{}),Source.d_sz(),Candidate.o2()),
      g(Source.d_sz(),{==},Candidate.o2(),singleton_member(Index.At(4n),Candidate.o2()))))

def main_false_satisfies_rejected(
    sat: Core.Satisfies<5n,Index.At(4n),main_core(),Candidate.config(False{})>) -> Empty:
  match sat:
    case Core.Satisfies{ty,ro,lo,ab,gr,dd}:
      main_false_groups_rejected(gr)

# ============================================================================
# Section 3: Guarded 3-Declaration Compatibility Core & Witness
# ============================================================================

def guarded_rcore() -> Core.Core<3n>:
  Core.of_ast(Source.guarded_ast(),Source.g_sing())

def guarded_sel_exp_ok(+d: Index.At(3n),
    hd: {Core.explicit_abstract_at(3n,guarded_rcore(),d) == True{} : Bool}) ->
    ({EffCore.row_abstract(3n,Source.guarded_core(),d) == True{} : Bool} &
     {EffCore.row_parent(3n,Source.guarded_core(),d) == None{} : Maybe<&2,Index.At(3n)>}):
  match d:
    case Index.ZeroIndex{}:
      Index.absurd({EffCore.row_abstract(3n,Source.guarded_core(),Source.g_sing()) == True{} : Bool} &
        {EffCore.row_parent(3n,Source.guarded_core(),Source.g_sing()) == None{} : Maybe<&2,Index.At(3n)>},Logic.false_true(hd))
    case Index.NextIndex{Index.ZeroIndex{}}:
      Index.absurd({EffCore.row_abstract(3n,Source.guarded_core(),Source.g_sub()) == True{} : Bool} &
        {EffCore.row_parent(3n,Source.guarded_core(),Source.g_sub()) == None{} : Maybe<&2,Index.At(3n)>},Logic.false_true(hd))
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}: ({==},{==})
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}:
      Index.absurd({EffCore.row_abstract(3n,Source.guarded_core(),Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}) == True{} : Bool} &
        {EffCore.row_parent(3n,Source.guarded_core(),Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}) == None{} : Maybe<&2,Index.At(3n)>},emp)

def guarded_sel_par_none_exp(+d: Index.At(3n),
    hp: {EffCore.row_parent(3n,Source.guarded_core(),d) == None{} : Maybe<&2,Index.At(3n)>},
    ha: {EffCore.row_abstract(3n,Source.guarded_core(),d) == True{} : Bool}) ->
    {Core.explicit_abstract_at(3n,guarded_rcore(),d) == True{} : Bool}:
  match d:
    case Index.ZeroIndex{}: Index.absurd({False{} == True{} : Bool},Logic.false_true(ha))
    case Index.NextIndex{Index.ZeroIndex{}}: Index.absurd({False{} == True{} : Bool},Logic.false_true(ha))
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}: {==}
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}:
      Index.absurd({Core.explicit_abstract_at(3n,guarded_rcore(),Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}) == True{} : Bool},emp)

def guarded_sel_sup_ok(+d: Index.At(3n), +c: Index.At(3n),
    hs: {EffCore.row_super(3n,Source.guarded_core(),d) == Some{c} : Maybe<&2,Index.At(3n)>}) ->
    ({Core.explicit_abstract_at(3n,guarded_rcore(),c) == True{} : Bool} &
     {EffCore.row_ref(3n,Source.guarded_core(),c) == FamilyRef.Basic{} : FamilyRef.Reference<Index.At(3n)>}):
  match d:
    case Index.ZeroIndex{}:
      none_some_absurd(Index.At(3n),
        {Core.explicit_abstract_at(3n,guarded_rcore(),c) == True{} : Bool} &
        {EffCore.row_ref(3n,Source.guarded_core(),c) == FamilyRef.Basic{} : FamilyRef.Reference<Index.At(3n)>},c,hs)
    case Index.NextIndex{Index.ZeroIndex{}}:
      %Views.some_idx_inj(3n,Source.g_abs(),c,hs) :
        ({Core.explicit_abstract_at(3n,guarded_rcore(),_) == True{} : Bool} &
         {EffCore.row_ref(3n,Source.guarded_core(),_) == FamilyRef.Basic{} : FamilyRef.Reference<Index.At(3n)>})
      ({==},{==})
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      none_some_absurd(Index.At(3n),
        {Core.explicit_abstract_at(3n,guarded_rcore(),c) == True{} : Bool} &
        {EffCore.row_ref(3n,Source.guarded_core(),c) == FamilyRef.Basic{} : FamilyRef.Reference<Index.At(3n)>},c,hs)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}:
      Index.absurd(
        {Core.explicit_abstract_at(3n,guarded_rcore(),c) == True{} : Bool} &
        {EffCore.row_ref(3n,Source.guarded_core(),c) == FamilyRef.Basic{} : FamilyRef.Reference<Index.At(3n)>},emp)

def guarded_sel_tgt_ok(+d: Index.At(3n), +t: Index.At(3n),
    ht: {EffCore.row_target(3n,Source.guarded_core(),d) == Some{t} : Maybe<&2,Index.At(3n)>}) ->
    {FamilyRef.present(Index.At(3n),EffCore.row_parent(3n,Source.guarded_core(),d)) == True{} : Bool}:
  match d:
    case Index.ZeroIndex{}:
      none_some_absurd(Index.At(3n),{FamilyRef.present(Index.At(3n),EffCore.row_parent(3n,Source.guarded_core(),Source.g_sing())) == True{} : Bool},t,ht)
    case Index.NextIndex{Index.ZeroIndex{}}:
      none_some_absurd(Index.At(3n),{FamilyRef.present(Index.At(3n),EffCore.row_parent(3n,Source.guarded_core(),Source.g_sub())) == True{} : Bool},t,ht)
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      none_some_absurd(Index.At(3n),{FamilyRef.present(Index.At(3n),EffCore.row_parent(3n,Source.guarded_core(),Source.g_abs())) == True{} : Bool},t,ht)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}:
      Index.absurd({FamilyRef.present(Index.At(3n),EffCore.row_parent(3n,Source.guarded_core(),Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}})) == True{} : Bool},emp)

def guarded_sel_subrank(+d: Index.At(3n), +c: Index.At(3n),
    hd: {Core.explicit_abstract_at(3n,guarded_rcore(),d) == True{} : Bool},
    hs: {EffCore.row_super(3n,Source.guarded_core(),c) == Some{d} : Maybe<&2,Index.At(3n)>}) ->
    Order.LE(1n+Finite.get(Nat,3n,Source.guarded_rank_vec(),c),Finite.get(Nat,3n,Source.guarded_rank_vec(),d)):
  match c:
    case Index.ZeroIndex{}:
      none_some_absurd(Index.At(3n),Order.LE(1n+Finite.get(Nat,3n,Source.guarded_rank_vec(),Source.g_sing()),Finite.get(Nat,3n,Source.guarded_rank_vec(),d)),d,hs)
    case Index.NextIndex{Index.ZeroIndex{}}:
      %Views.some_idx_inj(3n,Source.g_abs(),d,hs) :
        Order.LE(1n+Finite.get(Nat,3n,Source.guarded_rank_vec(),Source.g_sub()),Finite.get(Nat,3n,Source.guarded_rank_vec(),_))
      Unit{}
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      none_some_absurd(Index.At(3n),Order.LE(1n+Finite.get(Nat,3n,Source.guarded_rank_vec(),Source.g_abs()),Finite.get(Nat,3n,Source.guarded_rank_vec(),d)),d,hs)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}:
      Index.absurd(Order.LE(1n+Finite.get(Nat,3n,Source.guarded_rank_vec(),Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}),Finite.get(Nat,3n,Source.guarded_rank_vec(),d)),emp)

def guarded_sel_parentrank(+d: Index.At(3n), +p: Index.At(3n),
    hd: {Core.explicit_abstract_at(3n,guarded_rcore(),d) == False{} : Bool},
    hp: {EffCore.row_parent(3n,Source.guarded_core(),d) == Some{p} : Maybe<&2,Index.At(3n)>}) ->
    Order.LE(1n+Finite.get(Nat,3n,Source.guarded_rank_vec(),p),Finite.get(Nat,3n,Source.guarded_rank_vec(),d)):
  match d:
    case Index.ZeroIndex{}:
      none_some_absurd(Index.At(3n),Order.LE(1n+Finite.get(Nat,3n,Source.guarded_rank_vec(),p),Finite.get(Nat,3n,Source.guarded_rank_vec(),Source.g_sing())),p,hp)
    case Index.NextIndex{Index.ZeroIndex{}}:
      %Views.some_idx_inj(3n,Source.g_sing(),p,hp) :
        Order.LE(1n+Finite.get(Nat,3n,Source.guarded_rank_vec(),_),Finite.get(Nat,3n,Source.guarded_rank_vec(),Source.g_sub()))
      Unit{}
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      none_some_absurd(Index.At(3n),Order.LE(1n+Finite.get(Nat,3n,Source.guarded_rank_vec(),p),Finite.get(Nat,3n,Source.guarded_rank_vec(),Source.g_abs())),p,hp)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}:
      Index.absurd(Order.LE(1n+Finite.get(Nat,3n,Source.guarded_rank_vec(),p),Finite.get(Nat,3n,Source.guarded_rank_vec(),Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}})),emp)

def guarded_selected() -> Core.Selected(3n,guarded_rcore()):
  (guarded_sel_exp_ok,
   (guarded_sel_par_none_exp,
    (guarded_sel_sup_ok,
     (guarded_sel_tgt_ok,
      (Source.guarded_rank_vec(),(guarded_sel_subrank,guarded_sel_parentrank))))))

def guarded_cast_in_head(+d: Index.At(3n), -u1: Index.At(2n), -u2: Index.At(2n),
    eq: {u1 == u2 : Index.At(2n)},
    mem: Structural.InHead(3n,Index.At(2n),Candidate.guarded_config(),d,u1)) ->
    Structural.InHead(3n,Index.At(2n),Candidate.guarded_config(),d,u2):
  %eq : Structural.InHead(3n,Index.At(2n),Candidate.guarded_config(),d,_)
  mem

def guarded_contains_typed_at(+d: Index.At(3n), +p: Index.At(2n), +x: Index.At(2n),
    mem: Structural.InContains(3n,Index.At(2n),Candidate.guarded_config(),d,p,x)) ->
    (Structural.InHead(3n,Index.At(2n),Candidate.guarded_config(),d,x) &
     (&c: Index.At(3n) ->
       ({EffCore.row_parent(3n,Source.guarded_core(),d) == Some{c} : Maybe<&2,Index.At(3n)>} &
        Structural.InHead(3n,Index.At(2n),Candidate.guarded_config(),c,p)))):
  match d:
    case Index.ZeroIndex{}:
      empty_member_absurd(Pair.LinkPair<Index.At(2n),Index.At(2n)>,
        Structural.InHead(3n,Index.At(2n),Candidate.guarded_config(),Source.g_sing(),x) &
        (&c: Index.At(3n) -> ({EffCore.row_parent(3n,Source.guarded_core(),Source.g_sing()) == Some{c} : Maybe<&2,Index.At(3n)>} &
          Structural.InHead(3n,Index.At(2n),Candidate.guarded_config(),c,p))),Pair.LinkPair{p,x},mem)
    case Index.NextIndex{Index.ZeroIndex{}}:
      with_pair_type(
        {Candidate.g0() == p : Index.At(2n)},
        {Candidate.g1() == x : Index.At(2n)},
        Structural.InHead(3n,Index.At(2n),Candidate.guarded_config(),Source.g_sub(),x) &
        (&c: Index.At(3n) -> ({EffCore.row_parent(3n,Source.guarded_core(),Source.g_sub()) == Some{c} : Maybe<&2,Index.At(3n)>} &
          Structural.InHead(3n,Index.At(2n),Candidate.guarded_config(),c,p))),
        singleton_pair_member_eqs(Index.At(2n),Index.At(2n),Candidate.g0(),Candidate.g1(),p,x,mem),
        ep => ex =>
          (guarded_cast_in_head(Source.g_sub(),Candidate.g1(),x,ex,singleton_member(Index.At(2n),Candidate.g1())),
           (Source.g_sing(),({==},
             guarded_cast_in_head(Source.g_sing(),Candidate.g0(),p,ep,singleton_member(Index.At(2n),Candidate.g0()))))))
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      empty_member_absurd(Pair.LinkPair<Index.At(2n),Index.At(2n)>,
        Structural.InHead(3n,Index.At(2n),Candidate.guarded_config(),Source.g_abs(),x) &
        (&c: Index.At(3n) -> ({EffCore.row_parent(3n,Source.guarded_core(),Source.g_abs()) == Some{c} : Maybe<&2,Index.At(3n)>} &
          Structural.InHead(3n,Index.At(2n),Candidate.guarded_config(),c,p))),Pair.LinkPair{p,x},mem)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}:
      Index.absurd(
        Structural.InHead(3n,Index.At(2n),Candidate.guarded_config(),Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}},x) &
        (&c: Index.At(3n) -> ({EffCore.row_parent(3n,Source.guarded_core(),Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}) == Some{c} : Maybe<&2,Index.At(3n)>} &
          Structural.InHead(3n,Index.At(2n),Candidate.guarded_config(),c,p))),emp)

def guarded_deref_typed_at(+d: Index.At(3n), +x: Index.At(2n), +t: Index.At(2n),
    mem: Structural.InDeref(3n,Index.At(2n),Candidate.guarded_config(),d,x,t)) ->
    (Structural.InHead(3n,Index.At(2n),Candidate.guarded_config(),d,x) &
     (&c: Index.At(3n) ->
       ({EffCore.row_target(3n,Source.guarded_core(),d) == Some{c} : Maybe<&2,Index.At(3n)>} &
        Structural.InHead(3n,Index.At(2n),Candidate.guarded_config(),c,t)))):
  match d:
    case Index.ZeroIndex{}:
      empty_member_absurd(Pair.LinkPair<Index.At(2n),Index.At(2n)>,
        Structural.InHead(3n,Index.At(2n),Candidate.guarded_config(),Source.g_sing(),x) &
        (&c: Index.At(3n) -> ({EffCore.row_target(3n,Source.guarded_core(),Source.g_sing()) == Some{c} : Maybe<&2,Index.At(3n)>} &
          Structural.InHead(3n,Index.At(2n),Candidate.guarded_config(),c,t))),Pair.LinkPair{x,t},mem)
    case Index.NextIndex{Index.ZeroIndex{}}:
      empty_member_absurd(Pair.LinkPair<Index.At(2n),Index.At(2n)>,
        Structural.InHead(3n,Index.At(2n),Candidate.guarded_config(),Source.g_sub(),x) &
        (&c: Index.At(3n) -> ({EffCore.row_target(3n,Source.guarded_core(),Source.g_sub()) == Some{c} : Maybe<&2,Index.At(3n)>} &
          Structural.InHead(3n,Index.At(2n),Candidate.guarded_config(),c,t))),Pair.LinkPair{x,t},mem)
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      empty_member_absurd(Pair.LinkPair<Index.At(2n),Index.At(2n)>,
        Structural.InHead(3n,Index.At(2n),Candidate.guarded_config(),Source.g_abs(),x) &
        (&c: Index.At(3n) -> ({EffCore.row_target(3n,Source.guarded_core(),Source.g_abs()) == Some{c} : Maybe<&2,Index.At(3n)>} &
          Structural.InHead(3n,Index.At(2n),Candidate.guarded_config(),c,t))),Pair.LinkPair{x,t},mem)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}:
      Index.absurd(
        Structural.InHead(3n,Index.At(2n),Candidate.guarded_config(),Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}},x) &
        (&c: Index.At(3n) -> ({EffCore.row_target(3n,Source.guarded_core(),Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}) == Some{c} : Maybe<&2,Index.At(3n)>} &
          Structural.InHead(3n,Index.At(2n),Candidate.guarded_config(),c,t))),emp)

def guarded_typed() -> Structural.Typed(3n,Index.At(2n),Source.guarded_core(),Candidate.guarded_config()):
  (d => p => x => mem => guarded_contains_typed_at(d,p,x,mem),
   d => x => t => mem => guarded_deref_typed_at(d,x,t,mem))

def guarded_root_not_in_nonroot(+d: Index.At(3n),
    hne: {d == Source.g_sing() : Index.At(3n)} -> Empty,
    mem: Structural.InHead(3n,Index.At(2n),Candidate.guarded_config(),d,Candidate.g0())) -> Empty:
  match d:
    case Index.ZeroIndex{}: hne({==})
    case Index.NextIndex{Index.ZeroIndex{}}:
      idx_eq_absurd(2n,Candidate.g1(),Candidate.g0(),{==},singleton_member_eq(Index.At(2n),Candidate.g1(),Candidate.g0(),mem))
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      idx_eq_absurd(2n,Candidate.g1(),Candidate.g0(),{==},singleton_member_eq(Index.At(2n),Candidate.g1(),Candidate.g0(),mem))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}: emp

def guarded_root_cover(+x: Index.At(2n)) ->
    Either<&1,&1,{x == Candidate.g0() : Index.At(2n)},
      &d: Index.At(3n) -> (({d == Source.g_sing() : Index.At(3n)} -> Empty) &
        Structural.InHead(3n,Index.At(2n),Candidate.guarded_config(),d,x))>:
  match x:
    case Index.ZeroIndex{}: Inl{{==}}
    case Index.NextIndex{Index.ZeroIndex{}}:
      Inr{(Source.g_sub(),(eq => idx_eq_absurd(3n,Source.g_sub(),Source.g_sing(),{==},eq),singleton_member(Index.At(2n),Candidate.g1())))}
    case Index.NextIndex{Index.NextIndex{emp}}:
      Index.absurd(Either<&1,&1,{Index.NextIndex{Index.NextIndex{emp}} == Candidate.g0() : Index.At(2n)},
        &d: Index.At(3n) -> (({d == Source.g_sing() : Index.At(3n)} -> Empty) &
          Structural.InHead(3n,Index.At(2n),Candidate.guarded_config(),d,Index.NextIndex{Index.NextIndex{emp}}))>,emp)

def guarded_rooted() -> Structural.Rooted(3n,Index.At(2n),Source.guarded_core(),Candidate.guarded_config()):
  ((singleton_member(Index.At(2n),Candidate.g0()),
    x => hx => Equal.sym(Index.At(2n),Candidate.g0(),x,singleton_member_eq(Index.At(2n),Candidate.g0(),x,hx))),
   (d => hne => mem => guarded_root_not_in_nonroot(d,hne,mem),
    x => guarded_root_cover(x)))

def guarded_inherits_at(+d: Index.At(3n), +c: Index.At(3n),
    hsup: {EffCore.row_super(3n,Source.guarded_core(),d) == Some{c} : Maybe<&2,Index.At(3n)>},
    +x: Index.At(2n), hx: Structural.InHead(3n,Index.At(2n),Candidate.guarded_config(),d,x)) ->
    Structural.InHead(3n,Index.At(2n),Candidate.guarded_config(),c,x):
  match d:
    case Index.ZeroIndex{}:
      none_some_absurd(Index.At(3n),Structural.InHead(3n,Index.At(2n),Candidate.guarded_config(),c,x),c,hsup)
    case Index.NextIndex{Index.ZeroIndex{}}:
      %Views.some_idx_inj(3n,Source.g_abs(),c,hsup) :
        Structural.InHead(3n,Index.At(2n),Candidate.guarded_config(),_,x)
      guarded_cast_in_head(Source.g_abs(),Candidate.g1(),x,
        singleton_member_eq(Index.At(2n),Candidate.g1(),x,hx),
        singleton_member(Index.At(2n),Candidate.g1()))
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      none_some_absurd(Index.At(3n),Structural.InHead(3n,Index.At(2n),Candidate.guarded_config(),c,x),c,hsup)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}:
      Index.absurd(Structural.InHead(3n,Index.At(2n),Candidate.guarded_config(),c,x),emp)

def guarded_parents_at(+d: Index.At(3n), +c: Index.At(3n),
    hpar: {EffCore.row_parent(3n,Source.guarded_core(),d) == Some{c} : Maybe<&2,Index.At(3n)>},
    +x: Index.At(2n), hx: Structural.InHead(3n,Index.At(2n),Candidate.guarded_config(),d,x)) ->
    Structural.UniqueParent(3n,Index.At(2n),Candidate.guarded_config(),d,x):
  match d:
    case Index.ZeroIndex{}:
      none_some_absurd(Index.At(3n),Structural.UniqueParent(3n,Index.At(2n),Candidate.guarded_config(),Source.g_sing(),x),c,hpar)
    case Index.NextIndex{Index.ZeroIndex{}}:
      unique_singleton_rel(Index.At(2n),Candidate.g0(),Candidate.g1(),x,
        singleton_member_eq(Index.At(2n),Candidate.g1(),x,hx))
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      none_some_absurd(Index.At(3n),Structural.UniqueParent(3n,Index.At(2n),Candidate.guarded_config(),Source.g_abs(),x),c,hpar)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}:
      Index.absurd(Structural.UniqueParent(3n,Index.At(2n),Candidate.guarded_config(),Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}},x),emp)

def guarded_references_at(+d: Index.At(3n), +c: Index.At(3n),
    htgt: {EffCore.row_target(3n,Source.guarded_core(),d) == Some{c} : Maybe<&2,Index.At(3n)>},
    +x: Index.At(2n), hx: Structural.InHead(3n,Index.At(2n),Candidate.guarded_config(),d,x)) ->
    Structural.UniqueDeref(3n,Index.At(2n),Candidate.guarded_config(),d,x):
  match d:
    case Index.ZeroIndex{}:
      none_some_absurd(Index.At(3n),Structural.UniqueDeref(3n,Index.At(2n),Candidate.guarded_config(),Source.g_sing(),x),c,htgt)
    case Index.NextIndex{Index.ZeroIndex{}}:
      none_some_absurd(Index.At(3n),Structural.UniqueDeref(3n,Index.At(2n),Candidate.guarded_config(),Source.g_sub(),x),c,htgt)
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      none_some_absurd(Index.At(3n),Structural.UniqueDeref(3n,Index.At(2n),Candidate.guarded_config(),Source.g_abs(),x),c,htgt)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}:
      Index.absurd(Structural.UniqueDeref(3n,Index.At(2n),Candidate.guarded_config(),Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}},x),emp)

def guarded_keys_at(+d: Index.At(3n),
    hk: {FamilyRef.kind(Index.At(3n),EffCore.row_ref(3n,Source.guarded_core(),d)) == Syntax.ReferenceSet{} : Syntax.DeclKind},
    +x: Index.At(2n), +y: Index.At(2n),
    ant: Structural.KeyAntecedent(3n,Index.At(2n),Candidate.guarded_config(),d,x,y)) -> {x == y : Index.At(2n)}:
  match d:
    case Index.ZeroIndex{}: basic_not_refset({x == y : Index.At(2n)},hk)
    case Index.NextIndex{Index.ZeroIndex{}}: basic_not_refset({x == y : Index.At(2n)},hk)
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}: basic_not_refset({x == y : Index.At(2n)},hk)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}: Index.absurd({x == y : Index.At(2n)},emp)

def guarded_mult_at(+d: Index.At(3n), +c: Index.At(3n),
    hpar: {EffCore.row_parent(3n,Source.guarded_core(),d) == Some{c} : Maybe<&2,Index.At(3n)>},
    +p: Index.At(2n), hp: Structural.InHead(3n,Index.At(2n),Candidate.guarded_config(),c,p)) ->
    Range.InRange(Structural.ContainsFiber<3n,Index.At(2n),Candidate.guarded_config(),d,p>,
      Index.At(2n),Structural.contains_fiber_key(3n,Index.At(2n),Candidate.guarded_config(),d,p),
      EffCore.row_mult(3n,Source.guarded_core(),d)):
  match d:
    case Index.ZeroIndex{}:
      none_some_absurd(Index.At(3n),
        Range.InRange(Structural.ContainsFiber<3n,Index.At(2n),Candidate.guarded_config(),Source.g_sing(),p>,
          Index.At(2n),Structural.contains_fiber_key(3n,Index.At(2n),Candidate.guarded_config(),Source.g_sing(),p),
          EffCore.row_mult(3n,Source.guarded_core(),Source.g_sing())),c,hpar)
    case Index.NextIndex{Index.ZeroIndex{}}:
      +ep: {Candidate.g0() == p : Index.At(2n)} =
        singleton_member_eq(Index.At(2n),Candidate.g0(),p,
          (%Equal.sym(Index.At(3n),Source.g_sing(),c,Views.some_idx_inj(3n,Source.g_sing(),c,hpar)) :
             Structural.InHead(3n,Index.At(2n),Candidate.guarded_config(),_,p)
           hp))
      singleton_in_range(
        Structural.ContainsFiber<3n,Index.At(2n),Candidate.guarded_config(),Source.g_sub(),p>,
        Index.At(2n),
        Structural.contains_fiber_key(3n,Index.At(2n),Candidate.guarded_config(),Source.g_sub(),p),
        Defaults.one(),
        Structural.ContainsFiber{Candidate.g1(),
          (%ep : Structural.Member<Pair.LinkPair<Index.At(2n),Index.At(2n)>,Candidate.singleton_g_pair(Candidate.g0(),Candidate.g1()),Pair.LinkPair{_,Candidate.g1()}>
           singleton_member(Pair.LinkPair<Index.At(2n),Index.At(2n)>,Pair.LinkPair{Candidate.g0(),Candidate.g1()}))},
        Candidate.g1(),
        w => cfib_singleton_obj(3n,Index.At(2n),Candidate.guarded_config(),Source.g_sub(),Candidate.g0(),Candidate.g1(),p,{==},w),
        w => cfib_singleton_obj(3n,Index.At(2n),Candidate.guarded_config(),Source.g_sub(),Candidate.g0(),Candidate.g1(),p,{==},w),
        w => cfib_singleton_obj(3n,Index.At(2n),Candidate.guarded_config(),Source.g_sub(),Candidate.g0(),Candidate.g1(),p,{==},w),
        w => cfib_singleton_obj(3n,Index.At(2n),Candidate.guarded_config(),Source.g_sub(),Candidate.g0(),Candidate.g1(),p,{==},w),
        (Unit{},Unit{}))
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      none_some_absurd(Index.At(3n),
        Range.InRange(Structural.ContainsFiber<3n,Index.At(2n),Candidate.guarded_config(),Source.g_abs(),p>,
          Index.At(2n),Structural.contains_fiber_key(3n,Index.At(2n),Candidate.guarded_config(),Source.g_abs(),p),
          EffCore.row_mult(3n,Source.guarded_core(),Source.g_abs())),c,hpar)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}:
      Index.absurd(
        Range.InRange(Structural.ContainsFiber<3n,Index.At(2n),Candidate.guarded_config(),Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}},p>,
          Index.At(2n),Structural.contains_fiber_key(3n,Index.At(2n),Candidate.guarded_config(),Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}},p),
          EffCore.row_mult(3n,Source.guarded_core(),Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}})),emp)

def guarded_local() -> Bridge.LocalConditions(3n,Index.At(2n),Source.guarded_core(),Candidate.guarded_config()):
  (d => c => hs => x => hx => guarded_inherits_at(d,c,hs,x,hx),
   (d => c => hp => x => hx => guarded_parents_at(d,c,hp,x,hx),
    (d => c => ht => x => hx => guarded_references_at(d,c,ht,x,hx),
     (d => hk => x => y => ant => guarded_keys_at(d,hk,x,y,ant),
      d => c => hp => p => hpm => guarded_mult_at(d,c,hp,p,hpm)))))

def guarded_sub_of_abs_eq(+c: Index.At(3n),
    hsup: {EffCore.row_super(3n,Source.guarded_core(),c) == Some{Source.g_abs()} : Maybe<&2,Index.At(3n)>}) ->
    {c == Source.g_sub() : Index.At(3n)}:
  match c:
    case Index.ZeroIndex{}: none_some_absurd(Index.At(3n),{Source.g_sing() == Source.g_sub() : Index.At(3n)},Source.g_abs(),hsup)
    case Index.NextIndex{Index.ZeroIndex{}}: {==}
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      none_some_absurd(Index.At(3n),{Source.g_abs() == Source.g_sub() : Index.At(3n)},Source.g_abs(),hsup)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}:
      Index.absurd({Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}} == Source.g_sub() : Index.At(3n)},emp)

def guarded_abstracts_at(+d: Index.At(3n),
    hexp: {Core.explicit_abstract_at(3n,guarded_rcore(),d) == True{} : Bool}) ->
    (Structural.AbstractCoverAt(3n,Index.At(2n),Source.guarded_core(),Candidate.guarded_config(),d) &
     Structural.AbstractDisjointAt(3n,Index.At(2n),Source.guarded_core(),Candidate.guarded_config(),d)):
  match d:
    case Index.ZeroIndex{}:
      Index.absurd(Structural.AbstractCoverAt(3n,Index.At(2n),Source.guarded_core(),Candidate.guarded_config(),Source.g_sing()) &
        Structural.AbstractDisjointAt(3n,Index.At(2n),Source.guarded_core(),Candidate.guarded_config(),Source.g_sing()),Logic.false_true(hexp))
    case Index.NextIndex{Index.ZeroIndex{}}:
      Index.absurd(Structural.AbstractCoverAt(3n,Index.At(2n),Source.guarded_core(),Candidate.guarded_config(),Source.g_sub()) &
        Structural.AbstractDisjointAt(3n,Index.At(2n),Source.guarded_core(),Candidate.guarded_config(),Source.g_sub()),Logic.false_true(hexp))
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      (x => hx =>
         (Source.g_sub(),({==},
           guarded_cast_in_head(Source.g_sub(),Candidate.g1(),x,
             singleton_member_eq(Index.At(2n),Candidate.g1(),x,hx),
             singleton_member(Index.At(2n),Candidate.g1())))),
       c => e => hc => he => hne => x => hcx => hex =>
         hne(Equal.trans(Index.At(3n),c,Source.g_sub(),e,
           guarded_sub_of_abs_eq(c,hc),Equal.sym(Index.At(3n),e,Source.g_sub(),guarded_sub_of_abs_eq(e,he)))))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}:
      Index.absurd(
        Structural.AbstractCoverAt(3n,Index.At(2n),Source.guarded_core(),Candidate.guarded_config(),Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}) &
        Structural.AbstractDisjointAt(3n,Index.At(2n),Source.guarded_core(),Candidate.guarded_config(),Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}),emp)

def guarded_abstracts() -> Core.Abstracts(3n,Index.At(2n),guarded_rcore(),Candidate.guarded_config()):
  d => hexp => guarded_abstracts_at(d,hexp)

def guarded_groups_at(+d: Index.At(3n),
    hexp: {Core.explicit_abstract_at(3n,guarded_rcore(),d) == False{} : Bool},
    +p: Index.At(2n), hp: Structural.InHead(3n,Index.At(2n),Candidate.guarded_config(),d,p)) ->
    GroupSupport.GroupInRange(Index.At(3n),
      GroupSupport.ChildObjectsFiber<3n,Index.At(2n),EffCore.core_family(3n,Source.guarded_core()),Candidate.guarded_config(),d,p>,
      Index.At(2n),EffCore.core_family(3n,Source.guarded_core()),d,
      GroupSupport.child_objects_key(3n,Index.At(2n),EffCore.core_family(3n,Source.guarded_core()),Candidate.guarded_config(),d,p)):
  match d:
    case Index.ZeroIndex{}:
      GroupSupport.GroupRangeBox{
        Range.zero_unbounded(
          GroupSupport.ChildObjectsFiber<3n,Index.At(2n),EffCore.core_family(3n,Source.guarded_core()),Candidate.guarded_config(),Source.g_sing(),p>,
          Index.At(2n),
          GroupSupport.child_objects_key(3n,Index.At(2n),EffCore.core_family(3n,Source.guarded_core()),Candidate.guarded_config(),Source.g_sing(),p))}
    case Index.NextIndex{Index.ZeroIndex{}}:
      GroupSupport.GroupRangeBox{
        Range.zero_unbounded(
          GroupSupport.ChildObjectsFiber<3n,Index.At(2n),EffCore.core_family(3n,Source.guarded_core()),Candidate.guarded_config(),Source.g_sub(),p>,
          Index.At(2n),
          GroupSupport.child_objects_key(3n,Index.At(2n),EffCore.core_family(3n,Source.guarded_core()),Candidate.guarded_config(),Source.g_sub(),p))}
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      Index.absurd(
        GroupSupport.GroupInRange(Index.At(3n),
          GroupSupport.ChildObjectsFiber<3n,Index.At(2n),EffCore.core_family(3n,Source.guarded_core()),Candidate.guarded_config(),Source.g_abs(),p>,
          Index.At(2n),EffCore.core_family(3n,Source.guarded_core()),Source.g_abs(),
          GroupSupport.child_objects_key(3n,Index.At(2n),EffCore.core_family(3n,Source.guarded_core()),Candidate.guarded_config(),Source.g_abs(),p)),
        Logic.false_true(Equal.sym(Bool,True{},False{},hexp)))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}:
      Index.absurd(
        GroupSupport.GroupInRange(Index.At(3n),
          GroupSupport.ChildObjectsFiber<3n,Index.At(2n),EffCore.core_family(3n,Source.guarded_core()),Candidate.guarded_config(),Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}},p>,
          Index.At(2n),EffCore.core_family(3n,Source.guarded_core()),Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}},
          GroupSupport.child_objects_key(3n,Index.At(2n),EffCore.core_family(3n,Source.guarded_core()),Candidate.guarded_config(),Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}},p)),emp)

def guarded_groups() -> Core.Groups(3n,Index.At(2n),guarded_rcore(),Candidate.guarded_config()):
  d => hexp => p => hp => guarded_groups_at(d,hexp,p,hp)

def guarded_expected_obj(+d: Index.At(3n)) -> Index.At(2n):
  match d:
    case Index.ZeroIndex{}: Candidate.g0()
    case Index.NextIndex{Index.ZeroIndex{}}: Candidate.g1()
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}: Candidate.g1()
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}: Index.absurd(Index.At(2n),emp)

def guarded_head_to_expected(+d: Index.At(3n), +x: Index.At(2n),
    hx: Structural.InHead(3n,Index.At(2n),Candidate.guarded_config(),d,x)) ->
    {guarded_expected_obj(d) == x : Index.At(2n)}:
  match d:
    case Index.ZeroIndex{}: singleton_member_eq(Index.At(2n),Candidate.g0(),x,hx)
    case Index.NextIndex{Index.ZeroIndex{}}: singleton_member_eq(Index.At(2n),Candidate.g1(),x,hx)
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}: singleton_member_eq(Index.At(2n),Candidate.g1(),x,hx)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}:
      Index.absurd({guarded_expected_obj(Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}) == x : Index.At(2n)},emp)

def guarded_same_obj_comparable(+d: Index.At(3n), +e: Index.At(3n),
    hsame: {EffCore.idx_eq(2n,guarded_expected_obj(d),guarded_expected_obj(e)) == True{} : Bool}) ->
    {Bool.or(EffCore.decide_ancestor(3n,Source.guarded_core(),d,e),EffCore.decide_ancestor(3n,Source.guarded_core(),e,d)) == True{} : Bool}:
  match d:
    case Index.ZeroIndex{}:
      match e:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{Index.ZeroIndex{}}: Index.absurd({False{} == True{} : Bool},Logic.false_true(hsame))
        case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}: Index.absurd({False{} == True{} : Bool},Logic.false_true(hsame))
        case Index.NextIndex{Index.NextIndex{Index.NextIndex{emp2}}}:
          Index.absurd({Bool.or(EffCore.decide_ancestor(3n,Source.guarded_core(),Source.g_sing(),Index.NextIndex{Index.NextIndex{Index.NextIndex{emp2}}}),EffCore.decide_ancestor(3n,Source.guarded_core(),Index.NextIndex{Index.NextIndex{Index.NextIndex{emp2}}},Source.g_sing())) == True{} : Bool},emp2)
    case Index.NextIndex{Index.ZeroIndex{}}:
      match e:
        case Index.ZeroIndex{}: Index.absurd({False{} == True{} : Bool},Logic.false_true(hsame))
        case Index.NextIndex{Index.ZeroIndex{}}: {==}
        case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}: {==}
        case Index.NextIndex{Index.NextIndex{Index.NextIndex{emp2}}}:
          Index.absurd({Bool.or(EffCore.decide_ancestor(3n,Source.guarded_core(),Source.g_sub(),Index.NextIndex{Index.NextIndex{Index.NextIndex{emp2}}}),EffCore.decide_ancestor(3n,Source.guarded_core(),Index.NextIndex{Index.NextIndex{Index.NextIndex{emp2}}},Source.g_sub())) == True{} : Bool},emp2)
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      match e:
        case Index.ZeroIndex{}: Index.absurd({False{} == True{} : Bool},Logic.false_true(hsame))
        case Index.NextIndex{Index.ZeroIndex{}}: {==}
        case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}: {==}
        case Index.NextIndex{Index.NextIndex{Index.NextIndex{emp2}}}:
          Index.absurd({Bool.or(EffCore.decide_ancestor(3n,Source.guarded_core(),Source.g_abs(),Index.NextIndex{Index.NextIndex{Index.NextIndex{emp2}}}),EffCore.decide_ancestor(3n,Source.guarded_core(),Index.NextIndex{Index.NextIndex{Index.NextIndex{emp2}}},Source.g_abs())) == True{} : Bool},emp2)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{emp1}}}:
      Index.absurd({Bool.or(EffCore.decide_ancestor(3n,Source.guarded_core(),Index.NextIndex{Index.NextIndex{Index.NextIndex{emp1}}},e),EffCore.decide_ancestor(3n,Source.guarded_core(),e,Index.NextIndex{Index.NextIndex{Index.NextIndex{emp1}}})) == True{} : Bool},emp1)

def guarded_disjoint() -> Structural.DeclarationDisjoint(3n,Index.At(2n),Source.guarded_core(),Candidate.guarded_config()):
  d => e => x => hd => he =>
    or_ancestors_sound(3n,Source.guarded_core(),d,e,
      EffCore.or_split(
        EffCore.decide_ancestor(3n,Source.guarded_core(),d,e),
        EffCore.decide_ancestor(3n,Source.guarded_core(),e,d),
        guarded_same_obj_comparable(d,e,
          EffCore.idx_eq_complete(2n,guarded_expected_obj(d),guarded_expected_obj(e),
            Equal.trans(Index.At(2n),guarded_expected_obj(d),x,guarded_expected_obj(e),
              guarded_head_to_expected(d,x,hd),
              Equal.sym(Index.At(2n),guarded_expected_obj(e),x,guarded_head_to_expected(e,x,he)))))))

def guarded_satisfies() -> Core.Satisfies<3n,Index.At(2n),guarded_rcore(),Candidate.guarded_config()>:
  Core.Satisfies{
    guarded_typed(),
    guarded_rooted(),
    guarded_local(),
    guarded_abstracts(),
    guarded_groups(),
    guarded_disjoint()
  }

def guarded_structural_satisfies() ->
    Structural.StructuralSatisfies<3n,Index.At(2n),Source.guarded_core(),Candidate.guarded_config()>:
  Compatibility.supported_input_compatibility_to(
    Source.guarded_ast(),Source.g_sing(),Index.At(2n),
    Candidate.guarded_config(),
    guarded_selected(),Source.guarded_core_supported(),
    guarded_satisfies())

def GuardedCompatWitness() -> Type:
  (@+d: Index.At(3n) ->
     {Core.explicit_abstract_at(3n,guarded_rcore(),d) ==
      EffCore.row_abstract(3n,Source.guarded_core(),d) : Bool}) &
  (Core.Satisfies<3n,Index.At(2n),guarded_rcore(),Candidate.guarded_config()> &
   Structural.StructuralSatisfies<3n,Index.At(2n),Source.guarded_core(),Candidate.guarded_config()>)

# [proof->req~clafer-inherited-realization~1]
def guarded_compat_witness() -> GuardedCompatWitness():
  (d => Compatibility.guarded_flags(3n,guarded_rcore(),guarded_selected(),Source.guarded_core_supported(),d),
   (guarded_satisfies(),guarded_structural_satisfies()))

# ============================================================================
# Section 4: Explicit Abstract Leaf Rejection (explicit_leaf_empty)
# ============================================================================

def leaf_rcore() -> Core.Core<2n>:
  Core.of_ast(Source.leaf_ast(),Source.l_sing())

def leaf_no_subtype(+c: Index.At(2n),
    hsup: {EffCore.row_super(2n,Source.leaf_core(),c) == Some{Source.l_leaf()} : Maybe<&2,Index.At(2n)>}) -> Empty:
  match c:
    case Index.ZeroIndex{}: none_some_absurd(Index.At(2n),Empty,Source.l_leaf(),hsup)
    case Index.NextIndex{Index.ZeroIndex{}}: none_some_absurd(Index.At(2n),Empty,Source.l_leaf(),hsup)
    case Index.NextIndex{Index.NextIndex{emp}}: emp

# [proof->req~clafer-inherited-realization~1]
def leaf_nonempty_rejected(
    abs: Core.Abstracts(2n,Index.At(2n),leaf_rcore(),Candidate.leaf_nonempty_config())) -> Empty:
  Core.explicit_leaf_empty(2n,Index.At(2n),leaf_rcore(),Candidate.leaf_nonempty_config(),
    abs,Source.l_leaf(),{==},leaf_no_subtype,Candidate.g1(),singleton_member(Index.At(2n),Candidate.g1()))

# ============================================================================
# Section 5: Single-Site Candidate Mutation Hooks
# ============================================================================

def selected_local_and_abstracts() ->
    (Bridge.LocalConditions(5n,Index.At(4n),Source.core(),Candidate.selected_config()) &
     Core.Abstracts(5n,Index.At(4n),main_core(),Candidate.selected_config())):
  (main_local(Candidate.include_child()),
   main_abstracts(Candidate.include_child()))

def verdict_of_bool(b: Bool) -> Nat:
  match b:
    case True{}: 1n
    case False{}: 0n

def selected_verdict() -> Nat:
  verdict_of_bool(Candidate.include_child())
