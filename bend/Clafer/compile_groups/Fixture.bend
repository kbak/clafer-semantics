import Base
import ./Source.bend as Source
import ./Candidate.bend as Candidate
import ./Support.bend as Support
import ./Groups.bend as Groups
import ./Semantics.bend as Semantics
import ../structural_semantics/Core.bend as Core
import ../structural_semantics/Structural.bend as Structural
import ../structural_semantics/AbstractMultiplicity.bend as AbstractMultiplicity
import ../structural_semantics/Interpret.bend as Interpret
import ../structural_semantics/Bridge.bend as Bridge
import ../compile_structure/Input.bend as CompileInput
import ../compile_structure/Family.bend as CompileFamily
import ../compile_basic/Compile.bend as Compile
import ../syntax/Context.bend as Context
import ../syntax/Data.bend as Syntax
import ../syntax/Defaults.bend as Defaults
import ../syntax/Traversal.bend as Traversal
import ../validity/Occurrence.bend as Occurrence
import ../shape/Roles.bend as ShapeRoles
import ../shape/Slots.bend as Slots
import ../mcs_family/Family.bend as Family
import ../mcs_family/Reference.bend as FamilyRef
import ../mcs_family/Occurrence.bend as FamOcc
import ../mcs_formulas/Code.bend as BankCode
import ../../FormalCD/structure/Raw.bend as Raw
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../../FormalCD/disciplines/FormulaSatisfaction.bend as FormulaSatisfaction
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/inclusion/Ambient.bend as Ambient
import ../../DPGraph/admitted/Pair.bend as Pair
import ../../DPGraph/admitted/Span.bend as Ends
import ../../DPGraph/family/Family.bend as SpanFamily
import ../../DPGraph/interpretation/Dispatch.bend as Dispatch
import ../../DPGraph/isomorphism/Iso.bend as Iso
import ../../DPGraph/multiplicity/Batch.bend as Batch
import ../../DPGraph/multiplicity/BatchedIso.bend as BatchedIso
import ../../DPGraph/multiplicity/Embedding.bend as Embedding
import ../../DPGraph/multiplicity/Finite.bend as Finite
import ../../DPGraph/multiplicity/Range.bend as Range
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/span/Span.bend as RawSpan
import ../../DPGraph/support/Core.bend as Key

# Kernel-checked positive & negative witnesses for #378 (req~clafer-compile-groups~1),
# mirroring Clafer.Compile.GroupExamples, GroupOverlapExamples, and EmptyGroupExamples.

# ============================================================================
# Section 1: Empty / Singleton / Subsingleton-Optional & Sum Equality Helpers
# ============================================================================

def with_member_poly(-U: Data, +v: Vertex.Code<U>, +u: U, -R: Type,
    mem: Structural.Member<U,v,u>,
    k: @+elem: Vertex.Carrier(U,v) ->
       Ambient.Equal(Vertex.Carrier(U,v),U,U,Vertex.embedding(U,v),Fn.identity(U),elem,u) -> R) -> R:
  match mem:
    case Structural.Member{elem,owned}: k(elem,owned)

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

def idx1_eq(+a: Index.At(1n), +b: Index.At(1n)) -> {a == b : Index.At(1n)}:
  match a:
    case Index.ZeroIndex{}:
      match b:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{eb}: Index.absurd({Index.ZeroIndex{} == Index.NextIndex{eb} : Index.At(1n)},eb)
    case Index.NextIndex{ea}:
      Index.absurd({Index.NextIndex{ea} == b : Index.At(1n)},ea)

def subsingleton_to_one_batch_step(-H: Data, +q: Nat, +h: H, +ht: Finite.Vec(H,q),
    rec: Batch.ForwardAt(Unit,Unit,H,Index.At(1n),
      Embedding.point(H),Embedding.point(Index.At(1n)),
      Iso.Code{x => z => Unit},q,ht)) ->
    Batch.ForwardAt(Unit,Unit,H,Index.At(1n),
      Embedding.point(H),Embedding.point(Index.At(1n)),
      Iso.Code{x => z => Unit},1n+q,Finite.Cell{h,ht}):
  match rec:
    case (+ys,rels):
      (Finite.Cell{Index.ZeroIndex{},ys},
       Finite.Cell{Iso.Rel{Iso.Witness{Unit{}},Ends.Ends{{==},{==}}},rels})

def subsingleton_to_one_batch(-H: Data, +len: Nat, +xs: Finite.Vec(H,len)) ->
    Batch.ForwardAt(Unit,Unit,H,Index.At(1n),
      Embedding.point(H),Embedding.point(Index.At(1n)),
      Iso.Code{h => z => Unit},len,xs):
  match len:
    case 0n: (Unit{},Unit{})
    case 1n+q:
      match xs:
        case Finite.Cell{h,ht}:
          subsingleton_to_one_batch_step(H,q,h,ht,subsingleton_to_one_batch(H,q,ht))

def optional_of_subsingleton(-H: Data, -I: Data, +key: Fn.Code<H,I>,
    sub: @+x1: H -> @+x2: H -> Key.Same(H,I,key,x1,x2)) ->
    Range.InRange(H,I,key,Defaults.optional()):
  (Embedding.empty(H,I,key),
   Embedding.Embedding{
     Iso.Code{h => z => Unit},
     len => xs => subsingleton_to_one_batch(H,len,xs),
     x1 => x2 => z1 => z2 => same => r1 => r2 => idx1_eq(z1,z2),
     x1 => x2 => z1 => z2 => same => r1 => r2 => sub(x1,x2)
   })

def is_inl_bool(-A: Data, -B: Data, e: Either<&2,&2,A,B>) -> Bool:
  match e:
    case Inl{a}: True{}
    case Inr{b}: False{}

def inl_inr_absurd(-A: Data, -B: Data, -R: Type, -a: A, -b: B,
    h: {Inl{a} == Inr{b} : Either<&2,&2,A,B>}) -> R:
  Index.absurd(R,
    Logic.false_true(
      Equal.sym(Bool,True{},False{},
        Equal.cong(Either<&2,&2,A,B>,Bool,is_inl_bool(A,B),Inl{a},Inr{b},h))))

def out_inr(-k: Nat, +dflt: Index.At(k), e: Candidate.Objects(k)) -> Index.At(k):
  match e:
    case Inl{a}: dflt
    case Inr{j}: j

def inr_inj(-k: Nat, +j1: Index.At(k), +j2: Index.At(k),
    h: {Inr{j1} == Inr{j2} : Candidate.Objects(k)}) -> {j1 == j2 : Index.At(k)}:
  Equal.cong(Candidate.Objects(k),Index.At(k),out_inr(k,j1),Inr{j1},Inr{j2},h)

def out_inl3(+dflt: Index.At(3n), e: Candidate.Objects(0n)) -> Index.At(3n):
  match e:
    case Inl{a}: a
    case Inr{j}: dflt

def is_s0(s: Index.At(3n)) -> Bool:
  match s:
    case Index.ZeroIndex{}: True{}
    case Index.NextIndex{r}: False{}

def is_obj_root(-k: Nat, e: Candidate.Objects(k)) -> Bool:
  match e:
    case Inl{s}: is_s0(s)
    case Inr{j}: False{}

def s0_s1_absurd(-k: Nat, -R: Type,
    h: {Candidate.obj_root(k) == Candidate.obj_ctx(k) : Candidate.Objects(k)}) -> R:
  Index.absurd(R,
    Logic.false_true(
      Equal.sym(Bool,True{},False{},
        Equal.cong(Candidate.Objects(k),Bool,is_obj_root(k),Candidate.obj_root(k),Candidate.obj_ctx(k),h))))

def none_some_absurd(-A: Data, -R: Type, -a: A, h: {None{} == Some{a} : Maybe<&2,A>}) -> R:
  Index.absurd(R,
    Logic.false_true(
      Equal.cong(Maybe<&2,A>,Bool,FamilyRef.present(A),None{},Some{a},h)))

# ============================================================================
# Section 2: Constraint-Free Authored Interpretation & Group Declarations
# ============================================================================

def no_constraints7(+g: Maybe<&2,Syntax.GroupCard>, q: CompileInput.ConstraintId<Source.ast(g)>) -> Empty:
  match q:
    case CompileInput.ConstraintId{c,k}:
      match c:
        case Index.ZeroIndex{}: k
        case Index.NextIndex{Index.ZeroIndex{}}: k
        case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}: k
        case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}: k
        case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}: k
        case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}: k
        case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}: k
        case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}}}: emp

def authored7(+g: Maybe<&2,Syntax.GroupCard>, -U: Data,
    q: CompileInput.ConstraintId<Source.ast(g)>,
    b: Graph.Code<Compile.extra_vertices(Source.ast(g),Source.attachments_for(g),q),
      Compile.extra_edges(Source.ast(g),Source.attachments_for(g),q),Vertex.Code<U>,Arrow.Code<U>>) -> Type:
  Empty

def authored7_ext(+g: Maybe<&2,Syntax.GroupCard>, -U: Data) ->
    Diagram.Extensional(CompileInput.ConstraintId<Source.ast(g)>,
      Compile.extra_vertices(Source.ast(g),Source.attachments_for(g)),
      Compile.extra_edges(Source.ast(g),Source.attachments_for(g)),
      Vertex.Code<U>,Arrow.Code<U>,authored7(g,U)):
  q => d1 => d2 => same => ev => ev

def no_constraints1(+gc: Syntax.GroupCard, q: CompileInput.ConstraintId<Source.empty_ast(gc)>) -> Empty:
  match q:
    case CompileInput.ConstraintId{c,k}:
      match c:
        case Index.ZeroIndex{}: k
        case Index.NextIndex{emp}: emp

def authored1(+gc: Syntax.GroupCard, -U: Data,
    q: CompileInput.ConstraintId<Source.empty_ast(gc)>,
    b: Graph.Code<Compile.extra_vertices(Source.empty_ast(gc),Source.empty_attachments(gc),q),
      Compile.extra_edges(Source.empty_ast(gc),Source.empty_attachments(gc),q),Vertex.Code<U>,Arrow.Code<U>>) -> Type:
  Empty

def authored1_ext(+gc: Syntax.GroupCard, -U: Data) ->
    Diagram.Extensional(CompileInput.ConstraintId<Source.empty_ast(gc)>,
      Compile.extra_vertices(Source.empty_ast(gc),Source.empty_attachments(gc)),
      Compile.extra_edges(Source.empty_ast(gc),Source.empty_attachments(gc)),
      Vertex.Code<U>,Arrow.Code<U>,authored1(gc,U)):
  q => d1 => d2 => same => ev => ev

# Structural compilation, emission, forgetting, gluing well-formedness & abstract non-emission.
def emitted_in_complete() ->
    Groups.GroupDeclared(Source.ast_xor(),Source.d0(),Source.hnodup_for(None{}),
      Source.attachments_for(None{}),Source.parent_gid(None{})):
  Groups.group_declared(Source.ast_xor(),Source.d0(),Source.hnodup_for(None{}),
    Source.attachments_for(None{}),Source.parent_gid(None{}))

def glued_emitted_in_diagram() ->
    Groups.GluedGroupDeclared(Source.ast_xor(),Source.d0(),Source.hnodup_for(None{}),
      Source.attachments_for(None{}),Source.parent_gid(None{})):
  Groups.glued_group_declared(Source.ast_xor(),Source.d0(),Source.hnodup_for(None{}),
    Source.attachments_for(None{}),Source.parent_gid(None{}))

def forget_recovers_compile() ->
    {Groups.forget_augmented(Source.ast_xor(),Source.d0(),
       Groups.compile_augmented(Source.ast_xor(),Source.d0(),Source.input_xor())) ==
     Compile.compile(Source.ast_xor(),Source.d0(),Source.input_xor()) :
     Groups.CompiledMCS(Source.ast_xor(),Source.d0())}:
  {==}

def glued_xor_diagram() ->
    Groups.GluedGroupsDiagram(Source.ast_xor(),Source.d0(),Source.attachments_for(None{})):
  Groups.glued_groups(Source.ast_xor(),Source.d0(),Source.attachments_for(None{}),Source.input_xor())

def abstract_at_false_true(-C: Data, +fam: Family.Code<C>, +c: C,
    hf: Family.AbstractAt(C,fam,c,False{}), ht: Family.AbstractAt(C,fam,c,True{})) -> Empty:
  match fam:
    case Family.Code{root,Fn.Code{row}}:
      Logic.false_true(Equal.trans(Bool,False{},Family.abstract(C,row(c)),True{},
        Equal.sym(Bool,Family.abstract(C,row(c)),False{},hf),ht))

def no_group_of_abstract(-C: Data, +fam: Family.Code<C>, +c: C,
    +habs: Family.AbstractAt(C,fam,c,True{}),
    bad: &gid: Support.Id<C,fam> -> {Support.id_val(C,fam,gid) == c : C}) -> Empty:
  match bad:
    case (Support.GroupId{val,conc},heq):
      +conc_c: Family.AbstractAt(C,fam,c,False{}) =
        %heq : Family.AbstractAt(C,fam,_,False{})
        conc
      abstract_at_false_true(C,fam,c,conc_c,habs)

def abstract_has_no_group(+g: Maybe<&2,Syntax.GroupCard>,
    bad: &gid: Groups.GroupId(Source.ast(g),Source.d0()) ->
      {Support.id_val(Occurrence.At(Source.ast(g)),CompileFamily.family_code(Source.ast(g),Source.d0()),gid) ==
       Source.d5() : Index.At(7n)}) -> Empty:
  no_group_of_abstract(Occurrence.At(Source.ast(g)),CompileFamily.family_code(Source.ast(g),Source.d0()),
    Source.d5(),{==},bad)

# ============================================================================
# Section 3: Parametric Typedness & Count Equivalence for config(k, which)
# ============================================================================

def slot_contains_to_heads_unboxed(+g: Maybe<&2,Syntax.GroupCard>, +k: Nat, +which: Finite.Vec(Index.At(3n),k),
    +slot: Index.At(3n), +c: Index.At(7n), +p_decl: Index.At(7n),
    +hpar_eq: {Core.row_parent(7n,Source.core_for(g),c) == Some{p_decl} : Maybe<&2,Index.At(7n)>},
    +hc_head: {Structural.head_at(7n,Candidate.Objects(k),Candidate.config(k,which),c) ==
               Candidate.slot_head_vcode(k,which,slot) : Vertex.Code<Candidate.Objects(k)>},
    +hp_head: {Structural.head_at(7n,Candidate.Objects(k),Candidate.config(k,which),p_decl) ==
               Candidate.singleton_vcode(Candidate.Objects(k),Candidate.obj_ctx(k)) : Vertex.Code<Candidate.Objects(k)>},
    +p: Candidate.Objects(k), +x: Candidate.Objects(k),
    +bh: Vertex.Box<Candidate.SlotHit<k,which,slot>>,
    +owned: {Candidate.slot_contains_pair(k,which,slot,Vertex.unbox(Candidate.SlotHit<k,which,slot>,bh)) ==
             Pair.LinkPair{p,x} : Pair.LinkPair<Candidate.Objects(k),Candidate.Objects(k)>}) ->
    Structural.InHead(7n,Candidate.Objects(k),Candidate.config(k,which),c,x) &
    (&p0: Index.At(7n) ->
      ({Core.row_parent(7n,Source.core_for(g),c) == Some{p0} : Maybe<&2,Index.At(7n)>} &
       Structural.InHead(7n,Candidate.Objects(k),Candidate.config(k,which),p0,p))):
  +ep: {Candidate.obj_ctx(k) == p : Candidate.Objects(k)} =
    Equal.cong(Pair.LinkPair<Candidate.Objects(k),Candidate.Objects(k)>,Candidate.Objects(k),
      Pair.left(Candidate.Objects(k),Candidate.Objects(k)),
      Candidate.slot_contains_pair(k,which,slot,Vertex.unbox(Candidate.SlotHit<k,which,slot>,bh)),
      Pair.LinkPair{p,x},owned)
  +ex: {Candidate.slot_head_obj(k,which,slot,Vertex.unbox(Candidate.SlotHit<k,which,slot>,bh)) == x : Candidate.Objects(k)} =
    Equal.cong(Pair.LinkPair<Candidate.Objects(k),Candidate.Objects(k)>,Candidate.Objects(k),
      Pair.right(Candidate.Objects(k),Candidate.Objects(k)),
      Candidate.slot_contains_pair(k,which,slot,Vertex.unbox(Candidate.SlotHit<k,which,slot>,bh)),
      Pair.LinkPair{p,x},owned)
  +hp_mem0: Structural.Member<Candidate.Objects(k),Candidate.singleton_vcode(Candidate.Objects(k),Candidate.obj_ctx(k)),p> =
    %ep : Structural.Member<Candidate.Objects(k),Candidate.singleton_vcode(Candidate.Objects(k),Candidate.obj_ctx(k)),_>
    singleton_member(Candidate.Objects(k),Candidate.obj_ctx(k))
  +hp_mem: Structural.InHead(7n,Candidate.Objects(k),Candidate.config(k,which),p_decl,p) =
    %h@Equal.sym(Vertex.Code<Candidate.Objects(k)>,
      Structural.head_at(7n,Candidate.Objects(k),Candidate.config(k,which),p_decl),
      Candidate.singleton_vcode(Candidate.Objects(k),Candidate.obj_ctx(k)),hp_head) :
      Structural.Member<Candidate.Objects(k),_,p>
    hp_mem0
  +hc_mem0: Structural.Member<Candidate.Objects(k),Candidate.slot_head_vcode(k,which,slot),x> =
    Structural.Member{bh,ex}
  +hc_mem: Structural.InHead(7n,Candidate.Objects(k),Candidate.config(k,which),c,x) =
    %h@Equal.sym(Vertex.Code<Candidate.Objects(k)>,
      Structural.head_at(7n,Candidate.Objects(k),Candidate.config(k,which),c),
      Candidate.slot_head_vcode(k,which,slot),hc_head) :
      Structural.Member<Candidate.Objects(k),_,x>
    hc_mem0
  (hc_mem,(p_decl,(hpar_eq,hp_mem)))

def slot_contains_to_heads(+g: Maybe<&2,Syntax.GroupCard>, +k: Nat, +which: Finite.Vec(Index.At(3n),k),
    +slot: Index.At(3n), +c: Index.At(7n), +p_decl: Index.At(7n),
    +hpar_eq: {Core.row_parent(7n,Source.core_for(g),c) == Some{p_decl} : Maybe<&2,Index.At(7n)>},
    +hc_head: {Structural.head_at(7n,Candidate.Objects(k),Candidate.config(k,which),c) ==
               Candidate.slot_head_vcode(k,which,slot) : Vertex.Code<Candidate.Objects(k)>},
    +hp_head: {Structural.head_at(7n,Candidate.Objects(k),Candidate.config(k,which),p_decl) ==
               Candidate.singleton_vcode(Candidate.Objects(k),Candidate.obj_ctx(k)) : Vertex.Code<Candidate.Objects(k)>},
    +p: Candidate.Objects(k), +x: Candidate.Objects(k),
    mem: Structural.Member<Pair.LinkPair<Candidate.Objects(k),Candidate.Objects(k)>,
      Candidate.slot_contains_vcode(k,which,slot),Pair.LinkPair{p,x}>) ->
    Structural.InHead(7n,Candidate.Objects(k),Candidate.config(k,which),c,x) &
    (&p0: Index.At(7n) ->
      ({Core.row_parent(7n,Source.core_for(g),c) == Some{p0} : Maybe<&2,Index.At(7n)>} &
       Structural.InHead(7n,Candidate.Objects(k),Candidate.config(k,which),p0,p))):
  with_member_poly(Pair.LinkPair<Candidate.Objects(k),Candidate.Objects(k)>,
    Candidate.slot_contains_vcode(k,which,slot),Pair.LinkPair{p,x},
    Structural.InHead(7n,Candidate.Objects(k),Candidate.config(k,which),c,x) &
    (&p0: Index.At(7n) ->
      ({Core.row_parent(7n,Source.core_for(g),c) == Some{p0} : Maybe<&2,Index.At(7n)>} &
       Structural.InHead(7n,Candidate.Objects(k),Candidate.config(k,which),p0,p))),
    mem,
    bh => owned =>
      slot_contains_to_heads_unboxed(g,k,which,slot,c,p_decl,hpar_eq,hc_head,hp_head,p,x,bh,owned))

def config_contains_typed_at(+g: Maybe<&2,Syntax.GroupCard>, +k: Nat, +which: Finite.Vec(Index.At(3n),k),
    +d: Index.At(7n), +p: Candidate.Objects(k), +x: Candidate.Objects(k),
    hcont: Structural.InContains(7n,Candidate.Objects(k),Candidate.config(k,which),d,p,x)) ->
    Structural.InHead(7n,Candidate.Objects(k),Candidate.config(k,which),d,x) &
    (&p0: Index.At(7n) ->
      ({Core.row_parent(7n,Source.core_for(g),d) == Some{p0} : Maybe<&2,Index.At(7n)>} &
       Structural.InHead(7n,Candidate.Objects(k),Candidate.config(k,which),p0,p))):
  match d:
    case Index.ZeroIndex{}:
      empty_member_absurd(Pair.LinkPair<Candidate.Objects(k),Candidate.Objects(k)>,
        Structural.InHead(7n,Candidate.Objects(k),Candidate.config(k,which),Source.d0(),x) &
        (&p0: Index.At(7n) -> ({Core.row_parent(7n,Source.core_for(g),Source.d0()) == Some{p0} : Maybe<&2,Index.At(7n)>} &
          Structural.InHead(7n,Candidate.Objects(k),Candidate.config(k,which),p0,p))),
        Pair.LinkPair{p,x},hcont)
    case Index.NextIndex{Index.ZeroIndex{}}:
      +eq: {Pair.LinkPair{Candidate.obj_root(k),Candidate.obj_ctx(k)} == Pair.LinkPair{p,x} :
            Pair.LinkPair<Candidate.Objects(k),Candidate.Objects(k)>} =
        singleton_member_eq(Pair.LinkPair<Candidate.Objects(k),Candidate.Objects(k)>,
          Pair.LinkPair{Candidate.obj_root(k),Candidate.obj_ctx(k)},Pair.LinkPair{p,x},hcont)
      +ep: {Candidate.obj_root(k) == p : Candidate.Objects(k)} =
        Equal.cong(Pair.LinkPair<Candidate.Objects(k),Candidate.Objects(k)>,Candidate.Objects(k),
          Pair.left(Candidate.Objects(k),Candidate.Objects(k)),
          Pair.LinkPair{Candidate.obj_root(k),Candidate.obj_ctx(k)},Pair.LinkPair{p,x},eq)
      +ex: {Candidate.obj_ctx(k) == x : Candidate.Objects(k)} =
        Equal.cong(Pair.LinkPair<Candidate.Objects(k),Candidate.Objects(k)>,Candidate.Objects(k),
          Pair.right(Candidate.Objects(k),Candidate.Objects(k)),
          Pair.LinkPair{Candidate.obj_root(k),Candidate.obj_ctx(k)},Pair.LinkPair{p,x},eq)
      +hx: Structural.InHead(7n,Candidate.Objects(k),Candidate.config(k,which),Source.d1(),x) =
        %ex : Structural.InHead(7n,Candidate.Objects(k),Candidate.config(k,which),Source.d1(),_)
        singleton_member(Candidate.Objects(k),Candidate.obj_ctx(k))
      +hp: Structural.InHead(7n,Candidate.Objects(k),Candidate.config(k,which),Source.d0(),p) =
        %ep : Structural.InHead(7n,Candidate.Objects(k),Candidate.config(k,which),Source.d0(),_)
        singleton_member(Candidate.Objects(k),Candidate.obj_root(k))
      (hx,(Source.d0(),({==},hp)))
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      slot_contains_to_heads(g,k,which,Candidate.s0(),Source.d2(),Source.d1(),{==},{==},{==},p,x,hcont)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      slot_contains_to_heads(g,k,which,Candidate.s1(),Source.d3(),Source.d1(),{==},{==},{==},p,x,hcont)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}:
      +eq: {Pair.LinkPair{Candidate.obj_root(k),Candidate.obj_target(k)} == Pair.LinkPair{p,x} :
            Pair.LinkPair<Candidate.Objects(k),Candidate.Objects(k)>} =
        singleton_member_eq(Pair.LinkPair<Candidate.Objects(k),Candidate.Objects(k)>,
          Pair.LinkPair{Candidate.obj_root(k),Candidate.obj_target(k)},Pair.LinkPair{p,x},hcont)
      +ep: {Candidate.obj_root(k) == p : Candidate.Objects(k)} =
        Equal.cong(Pair.LinkPair<Candidate.Objects(k),Candidate.Objects(k)>,Candidate.Objects(k),
          Pair.left(Candidate.Objects(k),Candidate.Objects(k)),
          Pair.LinkPair{Candidate.obj_root(k),Candidate.obj_target(k)},Pair.LinkPair{p,x},eq)
      +ex: {Candidate.obj_target(k) == x : Candidate.Objects(k)} =
        Equal.cong(Pair.LinkPair<Candidate.Objects(k),Candidate.Objects(k)>,Candidate.Objects(k),
          Pair.right(Candidate.Objects(k),Candidate.Objects(k)),
          Pair.LinkPair{Candidate.obj_root(k),Candidate.obj_target(k)},Pair.LinkPair{p,x},eq)
      +hx: Structural.InHead(7n,Candidate.Objects(k),Candidate.config(k,which),Source.d4(),x) =
        %ex : Structural.InHead(7n,Candidate.Objects(k),Candidate.config(k,which),Source.d4(),_)
        singleton_member(Candidate.Objects(k),Candidate.obj_target(k))
      +hp: Structural.InHead(7n,Candidate.Objects(k),Candidate.config(k,which),Source.d0(),p) =
        %ep : Structural.InHead(7n,Candidate.Objects(k),Candidate.config(k,which),Source.d0(),_)
        singleton_member(Candidate.Objects(k),Candidate.obj_root(k))
      (hx,(Source.d0(),({==},hp)))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}:
      empty_member_absurd(Pair.LinkPair<Candidate.Objects(k),Candidate.Objects(k)>,
        Structural.InHead(7n,Candidate.Objects(k),Candidate.config(k,which),Source.d5(),x) &
        (&p0: Index.At(7n) -> ({Core.row_parent(7n,Source.core_for(g),Source.d5()) == Some{p0} : Maybe<&2,Index.At(7n)>} &
          Structural.InHead(7n,Candidate.Objects(k),Candidate.config(k,which),p0,p))),
        Pair.LinkPair{p,x},hcont)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}:
      slot_contains_to_heads(g,k,which,Candidate.s2(),Source.d6(),Source.d5(),{==},{==},{==},p,x,hcont)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}}}:
      Index.absurd(
        Structural.InHead(7n,Candidate.Objects(k),Candidate.config(k,which),
          Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}}},x) &
        (&p0: Index.At(7n) -> ({Core.row_parent(7n,Source.core_for(g),
          Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}}}) == Some{p0} : Maybe<&2,Index.At(7n)>} &
          Structural.InHead(7n,Candidate.Objects(k),Candidate.config(k,which),p0,p))),
        emp)

def slot_deref_to_heads_unboxed(+g: Maybe<&2,Syntax.GroupCard>, +k: Nat, +which: Finite.Vec(Index.At(3n),k),
    +slot: Index.At(3n), +c: Index.At(7n),
    +hc_head: {Structural.head_at(7n,Candidate.Objects(k),Candidate.config(k,which),c) ==
               Candidate.slot_head_vcode(k,which,slot) : Vertex.Code<Candidate.Objects(k)>},
    +ht_eq: {Core.row_target(7n,Source.core_for(g),c) == Some{Source.d4()} : Maybe<&2,Index.At(7n)>},
    +x: Candidate.Objects(k), +t: Candidate.Objects(k),
    +bh: Vertex.Box<Candidate.SlotHit<k,which,slot>>,
    +owned: {Candidate.slot_deref_pair(k,which,slot,Vertex.unbox(Candidate.SlotHit<k,which,slot>,bh)) ==
             Pair.LinkPair{x,t} : Pair.LinkPair<Candidate.Objects(k),Candidate.Objects(k)>}) ->
    Structural.InHead(7n,Candidate.Objects(k),Candidate.config(k,which),c,x) &
    (&t0: Index.At(7n) ->
      ({Core.row_target(7n,Source.core_for(g),c) == Some{t0} : Maybe<&2,Index.At(7n)>} &
       Structural.InHead(7n,Candidate.Objects(k),Candidate.config(k,which),t0,t))):
  +ex: {Candidate.slot_head_obj(k,which,slot,Vertex.unbox(Candidate.SlotHit<k,which,slot>,bh)) == x : Candidate.Objects(k)} =
    Equal.cong(Pair.LinkPair<Candidate.Objects(k),Candidate.Objects(k)>,Candidate.Objects(k),
      Pair.left(Candidate.Objects(k),Candidate.Objects(k)),
      Candidate.slot_deref_pair(k,which,slot,Vertex.unbox(Candidate.SlotHit<k,which,slot>,bh)),
      Pair.LinkPair{x,t},owned)
  +et: {Candidate.obj_target(k) == t : Candidate.Objects(k)} =
    Equal.cong(Pair.LinkPair<Candidate.Objects(k),Candidate.Objects(k)>,Candidate.Objects(k),
      Pair.right(Candidate.Objects(k),Candidate.Objects(k)),
      Candidate.slot_deref_pair(k,which,slot,Vertex.unbox(Candidate.SlotHit<k,which,slot>,bh)),
      Pair.LinkPair{x,t},owned)
  +hx0: Structural.Member<Candidate.Objects(k),Candidate.slot_head_vcode(k,which,slot),x> =
    Structural.Member{bh,ex}
  +hx: Structural.InHead(7n,Candidate.Objects(k),Candidate.config(k,which),c,x) =
    %h@Equal.sym(Vertex.Code<Candidate.Objects(k)>,
      Structural.head_at(7n,Candidate.Objects(k),Candidate.config(k,which),c),
      Candidate.slot_head_vcode(k,which,slot),hc_head) :
      Structural.Member<Candidate.Objects(k),_,x>
    hx0
  +ht: Structural.InHead(7n,Candidate.Objects(k),Candidate.config(k,which),Source.d4(),t) =
    %et : Structural.InHead(7n,Candidate.Objects(k),Candidate.config(k,which),Source.d4(),_)
    singleton_member(Candidate.Objects(k),Candidate.obj_target(k))
  (hx,(Source.d4(),(ht_eq,ht)))

def slot_deref_to_heads(+g: Maybe<&2,Syntax.GroupCard>, +k: Nat, +which: Finite.Vec(Index.At(3n),k),
    +slot: Index.At(3n), +c: Index.At(7n),
    +hc_head: {Structural.head_at(7n,Candidate.Objects(k),Candidate.config(k,which),c) ==
               Candidate.slot_head_vcode(k,which,slot) : Vertex.Code<Candidate.Objects(k)>},
    +ht_eq: {Core.row_target(7n,Source.core_for(g),c) == Some{Source.d4()} : Maybe<&2,Index.At(7n)>},
    +x: Candidate.Objects(k), +t: Candidate.Objects(k),
    mem: Structural.Member<Pair.LinkPair<Candidate.Objects(k),Candidate.Objects(k)>,
      Candidate.slot_deref_vcode(k,which,slot),Pair.LinkPair{x,t}>) ->
    Structural.InHead(7n,Candidate.Objects(k),Candidate.config(k,which),c,x) &
    (&t0: Index.At(7n) ->
      ({Core.row_target(7n,Source.core_for(g),c) == Some{t0} : Maybe<&2,Index.At(7n)>} &
       Structural.InHead(7n,Candidate.Objects(k),Candidate.config(k,which),t0,t))):
  with_member_poly(Pair.LinkPair<Candidate.Objects(k),Candidate.Objects(k)>,
    Candidate.slot_deref_vcode(k,which,slot),Pair.LinkPair{x,t},
    Structural.InHead(7n,Candidate.Objects(k),Candidate.config(k,which),c,x) &
    (&t0: Index.At(7n) ->
      ({Core.row_target(7n,Source.core_for(g),c) == Some{t0} : Maybe<&2,Index.At(7n)>} &
       Structural.InHead(7n,Candidate.Objects(k),Candidate.config(k,which),t0,t))),
    mem,
    bh => owned =>
      slot_deref_to_heads_unboxed(g,k,which,slot,c,hc_head,ht_eq,x,t,bh,owned))

def config_deref_typed_at(+g: Maybe<&2,Syntax.GroupCard>, +k: Nat, +which: Finite.Vec(Index.At(3n),k),
    +d: Index.At(7n), +x: Candidate.Objects(k), +t: Candidate.Objects(k),
    hderef: Structural.InDeref(7n,Candidate.Objects(k),Candidate.config(k,which),d,x,t)) ->
    Structural.InHead(7n,Candidate.Objects(k),Candidate.config(k,which),d,x) &
    (&t0: Index.At(7n) ->
      ({Core.row_target(7n,Source.core_for(g),d) == Some{t0} : Maybe<&2,Index.At(7n)>} &
       Structural.InHead(7n,Candidate.Objects(k),Candidate.config(k,which),t0,t))):
  match d:
    case Index.ZeroIndex{}:
      empty_member_absurd(Pair.LinkPair<Candidate.Objects(k),Candidate.Objects(k)>,
        Structural.InHead(7n,Candidate.Objects(k),Candidate.config(k,which),Source.d0(),x) &
        (&t0: Index.At(7n) -> ({Core.row_target(7n,Source.core_for(g),Source.d0()) == Some{t0} : Maybe<&2,Index.At(7n)>} &
          Structural.InHead(7n,Candidate.Objects(k),Candidate.config(k,which),t0,t))),
        Pair.LinkPair{x,t},hderef)
    case Index.NextIndex{Index.ZeroIndex{}}:
      empty_member_absurd(Pair.LinkPair<Candidate.Objects(k),Candidate.Objects(k)>,
        Structural.InHead(7n,Candidate.Objects(k),Candidate.config(k,which),Source.d1(),x) &
        (&t0: Index.At(7n) -> ({Core.row_target(7n,Source.core_for(g),Source.d1()) == Some{t0} : Maybe<&2,Index.At(7n)>} &
          Structural.InHead(7n,Candidate.Objects(k),Candidate.config(k,which),t0,t))),
        Pair.LinkPair{x,t},hderef)
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      slot_deref_to_heads(g,k,which,Candidate.s0(),Source.d2(),{==},{==},x,t,hderef)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      slot_deref_to_heads(g,k,which,Candidate.s1(),Source.d3(),{==},{==},x,t,hderef)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}:
      empty_member_absurd(Pair.LinkPair<Candidate.Objects(k),Candidate.Objects(k)>,
        Structural.InHead(7n,Candidate.Objects(k),Candidate.config(k,which),Source.d4(),x) &
        (&t0: Index.At(7n) -> ({Core.row_target(7n,Source.core_for(g),Source.d4()) == Some{t0} : Maybe<&2,Index.At(7n)>} &
          Structural.InHead(7n,Candidate.Objects(k),Candidate.config(k,which),t0,t))),
        Pair.LinkPair{x,t},hderef)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}:
      empty_member_absurd(Pair.LinkPair<Candidate.Objects(k),Candidate.Objects(k)>,
        Structural.InHead(7n,Candidate.Objects(k),Candidate.config(k,which),Source.d5(),x) &
        (&t0: Index.At(7n) -> ({Core.row_target(7n,Source.core_for(g),Source.d5()) == Some{t0} : Maybe<&2,Index.At(7n)>} &
          Structural.InHead(7n,Candidate.Objects(k),Candidate.config(k,which),t0,t))),
        Pair.LinkPair{x,t},hderef)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}:
      slot_deref_to_heads(g,k,which,Candidate.s2(),Source.d6(),{==},{==},x,t,hderef)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}}}:
      Index.absurd(
        Structural.InHead(7n,Candidate.Objects(k),Candidate.config(k,which),
          Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}}},x) &
        (&t0: Index.At(7n) -> ({Core.row_target(7n,Source.core_for(g),
          Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}}}) == Some{t0} : Maybe<&2,Index.At(7n)>} &
          Structural.InHead(7n,Candidate.Objects(k),Candidate.config(k,which),t0,t))),
        emp)

def config_typed(+g: Maybe<&2,Syntax.GroupCard>, +k: Nat, +which: Finite.Vec(Index.At(3n),k)) ->
    Structural.Typed(7n,Candidate.Objects(k),Source.core_for(g),Candidate.config(k,which)):
  (d => p => x => hcont => config_contains_typed_at(g,k,which,d,p,x,hcont),
   d => x => t => hderef => config_deref_typed_at(g,k,which,d,x,t,hderef))

# Generic BatchChildTyped builder for any copyable per-witness head producer!
def build_bct_one_gen(+n: Nat, -U: Data, +m: Core.Core<n>, +fam: Family.Code<Index.At(n)>,
    +s: Structural.Configuration<n,U>, +p: Index.At(n), +x: U,
    typed: Structural.Typed(n,U,m,s),
    pcast: @+c: Index.At(n) -> @+a: Index.At(n) ->
      Family.ParentAt(Index.At(n),fam,c,Some{a}) -> {Core.row_parent(n,m,c) == Some{a} : Maybe<&2,Index.At(n)>},
    +w: Support.ChildObjectsFiber<n,U,fam,s,p,x>) ->
    Pair.LinkPair<
      Structural.InHead(n,U,s,Semantics.child_witness_anc(n,U,fam,s,p,x,w),x),
      Structural.InHead(n,U,s,Semantics.child_witness_decl(n,U,fam,s,p,x,w),Support.child_objects_obj(n,U,fam,s,p,x,w))>:
  match typed:
    case (ct,dt):
      match w:
        case Support.ChildObjectWitness{a,ha,c,pe,y0,hcont}:
          +a: Index.At(n) = a
          +c: Index.At(n) = c
          +y0: U = y0
          Semantics.child_fiber_heads_of_typed_res(n,U,m,s,a,c,pcast(c,a,pe),x,y0,ct(c,x,y0,hcont))

def build_bct_vec_go(+n: Nat, -U: Data, +m: Core.Core<n>, +fam: Family.Code<Index.At(n)>,
    +s: Structural.Configuration<n,U>, +p: Index.At(n), +x: U,
    +len: Nat, +ws: Finite.Vec(Support.ChildObjectsFiber<n,U,fam,s,p,x>,len),
    tcopies: Structural.Copies(len,Structural.Typed(n,U,m,s)),
    pcopies: Structural.Copies(len,
      @+c: Index.At(n) -> @+a: Index.At(n) ->
        Family.ParentAt(Index.At(n),fam,c,Some{a}) -> {Core.row_parent(n,m,c) == Some{a} : Maybe<&2,Index.At(n)>})) ->
    Semantics.ChildTypedVec(n,U,fam,s,p,x,len,ws):
  match len:
    case 0n: Unit{}
    case 1n+q:
      match ws:
        case Finite.Cell{w,wt}:
          match tcopies:
            case (t1,trest):
              match pcopies:
                case (p1,prest):
                  Finite.Cell{
                    build_bct_one_gen(n,U,m,fam,s,p,x,t1,p1,w),
                    build_bct_vec_go(n,U,m,fam,s,p,x,q,wt,trest,prest)}

def build_bct_vec(+n: Nat, -U: Data, +m: Core.Core<n>, +fam: Family.Code<Index.At(n)>,
    +s: Structural.Configuration<n,U>, +p: Index.At(n), +x: U,
    make_typed: @+k: Nat -> Structural.Copies(k,Structural.Typed(n,U,m,s)),
    parent_cast: @+k: Nat -> Structural.Copies(k,
      @+c: Index.At(n) -> @+a: Index.At(n) ->
        Family.ParentAt(Index.At(n),fam,c,Some{a}) -> {Core.row_parent(n,m,c) == Some{a} : Maybe<&2,Index.At(n)>}),
    +len: Nat, +ws: Finite.Vec(Support.ChildObjectsFiber<n,U,fam,s,p,x>,len)) ->
    Semantics.ChildTypedVec(n,U,fam,s,p,x,len,ws):
  build_bct_vec_go(n,U,m,fam,s,p,x,len,ws,make_typed(len),parent_cast(len))

def config_typed_copies(+g: Maybe<&2,Syntax.GroupCard>, +k: Nat, +which: Finite.Vec(Index.At(3n),k), +len: Nat) ->
    Structural.Copies(len,Structural.Typed(7n,Candidate.Objects(k),Source.core_for(g),Candidate.config(k,which))):
  match len:
    case 0n: Unit{}
    case 1n+q: (config_typed(g,k,which),config_typed_copies(g,k,which,q))

def core_id_pcast_copies(+n: Nat, +m: Core.Core<n>, +len: Nat) ->
    Structural.Copies(len,
      @+c: Index.At(n) -> @+a: Index.At(n) ->
        Family.ParentAt(Index.At(n),Core.core_family(n,m),c,Some{a}) ->
        {Core.row_parent(n,m,c) == Some{a} : Maybe<&2,Index.At(n)>}):
  match len:
    case 0n: Unit{}
    case 1n+q: (c => a => pe => pe, core_id_pcast_copies(n,m,q))

def ast_pcast_copies(+ast: Traversal.AST, +rf: Occurrence.At(ast), +len: Nat) ->
    Structural.Copies(len,
      @+c: Occurrence.At(ast) -> @+a: Occurrence.At(ast) ->
        Family.ParentAt(Occurrence.At(ast),CompileFamily.family_code(ast,rf),c,Some{a}) ->
        {Core.row_parent(Core.entry_count(ast),Core.erase_code(ast,rf),c) == Some{a} : Maybe<&2,Occurrence.At(ast)>}):
  match len:
    case 0n: Unit{}
    case 1n+q:
      (c => a => pe => Semantics.ast_parent_to_core(ast,rf,c,a,pe),
       ast_pcast_copies(ast,rf,q))

def config_core_bct(+g: Maybe<&2,Syntax.GroupCard>, +k: Nat, +which: Finite.Vec(Index.At(3n),k)) ->
    Semantics.BatchChildTyped(7n,Candidate.Objects(k),Core.core_family(7n,Source.core_for(g)),
      Candidate.config(k,which),Source.d1()):
  x => len => ws =>
    build_bct_vec(7n,Candidate.Objects(k),Source.core_for(g),Core.core_family(7n,Source.core_for(g)),
      Candidate.config(k,which),Source.d1(),x,
      q => config_typed_copies(g,k,which,q),
      q => core_id_pcast_copies(7n,Source.core_for(g),q),
      len,ws)

def config_ast_bct(+g: Maybe<&2,Syntax.GroupCard>, +k: Nat, +which: Finite.Vec(Index.At(3n),k)) ->
    Semantics.BatchChildTyped(7n,Candidate.Objects(k),CompileFamily.family_code(Source.ast(g),Source.d0()),
      Candidate.config(k,which),Source.d1()):
  x => len => ws =>
    build_bct_vec(7n,Candidate.Objects(k),Source.core_for(g),CompileFamily.family_code(Source.ast(g),Source.d0()),
      Candidate.config(k,which),Source.d1(),x,
      q => config_typed_copies(g,k,which,q),
      q => ast_pcast_copies(Source.ast(g),Source.d0(),q),
      len,ws)

# Constructive BatchedIso between ChildObjectsFiber(..., d1(), obj_ctx(k)) and Index.At(k).
def slot_contains_extract_idx(+k: Nat, +which: Finite.Vec(Index.At(3n),k), +slot: Index.At(3n),
    +y: Candidate.Objects(k),
    mem: Structural.Member<Pair.LinkPair<Candidate.Objects(k),Candidate.Objects(k)>,
      Candidate.slot_contains_vcode(k,which,slot),Pair.LinkPair{Candidate.obj_ctx(k),y}>) ->
    (&j: Index.At(k) -> {y == Inr{j} : Candidate.Objects(k)}):
  with_member_poly(Pair.LinkPair<Candidate.Objects(k),Candidate.Objects(k)>,
    Candidate.slot_contains_vcode(k,which,slot),Pair.LinkPair{Candidate.obj_ctx(k),y},
    &j: Index.At(k) -> {y == Inr{j} : Candidate.Objects(k)},
    mem,
    bh => owned =>
      (Candidate.hit_idx(k,which,slot,Vertex.unbox(Candidate.SlotHit<k,which,slot>,bh)),
       Equal.sym(Candidate.Objects(k),
         Inr{Candidate.hit_idx(k,which,slot,Vertex.unbox(Candidate.SlotHit<k,which,slot>,bh))},y,
         Equal.cong(Pair.LinkPair<Candidate.Objects(k),Candidate.Objects(k)>,Candidate.Objects(k),
           Pair.right(Candidate.Objects(k),Candidate.Objects(k)),
           Pair.LinkPair{Candidate.obj_ctx(k),Inr{Candidate.hit_idx(k,which,slot,Vertex.unbox(Candidate.SlotHit<k,which,slot>,bh))}},
           Pair.LinkPair{Candidate.obj_ctx(k),y},
           owned))))

def child_witness_extract_by_decl(+g: Maybe<&2,Syntax.GroupCard>, +k: Nat, +which: Finite.Vec(Index.At(3n),k),
    +a: Index.At(7n), +c: Index.At(7n),
    +pe: {Core.row_parent(7n,Source.core_for(g),c) == Some{a} : Maybe<&2,Index.At(7n)>},
    +y: Candidate.Objects(k),
    hcont: Structural.InContains(7n,Candidate.Objects(k),Candidate.config(k,which),c,Candidate.obj_ctx(k),y)) ->
    (&j: Index.At(k) -> {y == Inr{j} : Candidate.Objects(k)}):
  match c:
    case Index.ZeroIndex{}:
      none_some_absurd(Index.At(7n),&j: Index.At(k) -> {y == Inr{j} : Candidate.Objects(k)},a,pe)
    case Index.NextIndex{Index.ZeroIndex{}}:
      +eq: {Pair.LinkPair{Candidate.obj_root(k),Candidate.obj_ctx(k)} == Pair.LinkPair{Candidate.obj_ctx(k),y} :
            Pair.LinkPair<Candidate.Objects(k),Candidate.Objects(k)>} =
        singleton_member_eq(Pair.LinkPair<Candidate.Objects(k),Candidate.Objects(k)>,
          Pair.LinkPair{Candidate.obj_root(k),Candidate.obj_ctx(k)},Pair.LinkPair{Candidate.obj_ctx(k),y},hcont)
      s0_s1_absurd(k,&j: Index.At(k) -> {y == Inr{j} : Candidate.Objects(k)},
        Equal.cong(Pair.LinkPair<Candidate.Objects(k),Candidate.Objects(k)>,Candidate.Objects(k),
          Pair.left(Candidate.Objects(k),Candidate.Objects(k)),
          Pair.LinkPair{Candidate.obj_root(k),Candidate.obj_ctx(k)},Pair.LinkPair{Candidate.obj_ctx(k),y},eq))
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      slot_contains_extract_idx(k,which,Candidate.s0(),y,hcont)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      slot_contains_extract_idx(k,which,Candidate.s1(),y,hcont)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}:
      +eq: {Pair.LinkPair{Candidate.obj_root(k),Candidate.obj_target(k)} == Pair.LinkPair{Candidate.obj_ctx(k),y} :
            Pair.LinkPair<Candidate.Objects(k),Candidate.Objects(k)>} =
        singleton_member_eq(Pair.LinkPair<Candidate.Objects(k),Candidate.Objects(k)>,
          Pair.LinkPair{Candidate.obj_root(k),Candidate.obj_target(k)},Pair.LinkPair{Candidate.obj_ctx(k),y},hcont)
      s0_s1_absurd(k,&j: Index.At(k) -> {y == Inr{j} : Candidate.Objects(k)},
        Equal.cong(Pair.LinkPair<Candidate.Objects(k),Candidate.Objects(k)>,Candidate.Objects(k),
          Pair.left(Candidate.Objects(k),Candidate.Objects(k)),
          Pair.LinkPair{Candidate.obj_root(k),Candidate.obj_target(k)},Pair.LinkPair{Candidate.obj_ctx(k),y},eq))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}:
      none_some_absurd(Index.At(7n),&j: Index.At(k) -> {y == Inr{j} : Candidate.Objects(k)},a,pe)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}:
      slot_contains_extract_idx(k,which,Candidate.s2(),y,hcont)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}}}:
      Index.absurd(&j: Index.At(k) -> {y == Inr{j} : Candidate.Objects(k)},emp)

def child_witness_extract_idx(+g: Maybe<&2,Syntax.GroupCard>, +k: Nat, +which: Finite.Vec(Index.At(3n),k),
    w: Support.ChildObjectsFiber<7n,Candidate.Objects(k),Core.core_family(7n,Source.core_for(g)),
      Candidate.config(k,which),Source.d1(),Candidate.obj_ctx(k)>) ->
    (&j: Index.At(k) ->
      {Support.child_objects_obj(7n,Candidate.Objects(k),Core.core_family(7n,Source.core_for(g)),
         Candidate.config(k,which),Source.d1(),Candidate.obj_ctx(k),w) == Inr{j} : Candidate.Objects(k)}):
  match w:
    case Support.ChildObjectWitness{a,ha,c,pe,y,hcont}:
      child_witness_extract_by_decl(g,k,which,a,c,pe,y,hcont)

def idx_to_child_witness_by_slot(+g: Maybe<&2,Syntax.GroupCard>, +k: Nat, +which: Finite.Vec(Index.At(3n),k),
    +j: Index.At(k), +slot: Index.At(3n),
    +hslot: {Finite.get(Index.At(3n),k,which,j) == slot : Index.At(3n)}) ->
    (&w: Support.ChildObjectsFiber<7n,Candidate.Objects(k),Core.core_family(7n,Source.core_for(g)),
       Candidate.config(k,which),Source.d1(),Candidate.obj_ctx(k)> ->
      {Support.child_objects_obj(7n,Candidate.Objects(k),Core.core_family(7n,Source.core_for(g)),
         Candidate.config(k,which),Source.d1(),Candidate.obj_ctx(k),w) == Inr{j} : Candidate.Objects(k)}):
  match slot:
    case Index.ZeroIndex{}:
      +fam: Family.Code<Index.At(7n)> = Core.core_family(7n,Source.core_for(g))
      (Support.ChildObjectWitness{
         Source.d1(),Support.ancestor_refl(Index.At(7n),fam,Source.d1()),Source.d2(),{==},Inr{j},
         Structural.Member{Vertex.Box{Candidate.SlotHit{j,hslot}},{==}}},
       {==})
    case Index.NextIndex{Index.ZeroIndex{}}:
      +fam: Family.Code<Index.At(7n)> = Core.core_family(7n,Source.core_for(g))
      (Support.ChildObjectWitness{
         Source.d1(),Support.ancestor_refl(Index.At(7n),fam,Source.d1()),Source.d3(),{==},Inr{j},
         Structural.Member{Vertex.Box{Candidate.SlotHit{j,hslot}},{==}}},
       {==})
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      +fam: Family.Code<Index.At(7n)> = Core.core_family(7n,Source.core_for(g))
      (Support.ChildObjectWitness{
         Source.d5(),
         Support.ancestor_tail(Index.At(7n),fam,Source.d1(),Source.d1(),Source.d5(),
           Support.ancestor_refl(Index.At(7n),fam,Source.d1()),{==}),
         Source.d6(),{==},Inr{j},
         Structural.Member{Vertex.Box{Candidate.SlotHit{j,hslot}},{==}}},
       {==})
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}:
      +fam: Family.Code<Index.At(7n)> = Core.core_family(7n,Source.core_for(g))
      Index.absurd(
        &w: Support.ChildObjectsFiber<7n,Candidate.Objects(k),fam,
           Candidate.config(k,which),Source.d1(),Candidate.obj_ctx(k)> ->
          {Support.child_objects_obj(7n,Candidate.Objects(k),fam,
             Candidate.config(k,which),Source.d1(),Candidate.obj_ctx(k),w) == Inr{j} : Candidate.Objects(k)},
        emp)

def idx_to_child_witness(+g: Maybe<&2,Syntax.GroupCard>, +k: Nat, +which: Finite.Vec(Index.At(3n),k),
    +j: Index.At(k)) ->
    (&w: Support.ChildObjectsFiber<7n,Candidate.Objects(k),Core.core_family(7n,Source.core_for(g)),
       Candidate.config(k,which),Source.d1(),Candidate.obj_ctx(k)> ->
      {Support.child_objects_obj(7n,Candidate.Objects(k),Core.core_family(7n,Source.core_for(g)),
         Candidate.config(k,which),Source.d1(),Candidate.obj_ctx(k),w) == Inr{j} : Candidate.Objects(k)}):
  idx_to_child_witness_by_slot(g,k,which,j,Finite.get(Index.At(3n),k,which,j),{==})

def counted_iso_code(+g: Maybe<&2,Syntax.GroupCard>, +k: Nat, +which: Finite.Vec(Index.At(3n),k)) ->
    Iso.Code<
      Support.ChildObjectsFiber<7n,Candidate.Objects(k),Core.core_family(7n,Source.core_for(g)),
        Candidate.config(k,which),Source.d1(),Candidate.obj_ctx(k)>,
      Index.At(k)>:
  Iso.Code{w => j =>
    {Support.child_objects_obj(7n,Candidate.Objects(k),Core.core_family(7n,Source.core_for(g)),
       Candidate.config(k,which),Source.d1(),Candidate.obj_ctx(k),w) == Inr{j} : Candidate.Objects(k)}}

def counted_forth_step(+g: Maybe<&2,Syntax.GroupCard>, +k: Nat, +which: Finite.Vec(Index.At(3n),k), +q: Nat,
    +w: Support.ChildObjectsFiber<7n,Candidate.Objects(k),Core.core_family(7n,Source.core_for(g)),
      Candidate.config(k,which),Source.d1(),Candidate.obj_ctx(k)>,
    +wt: Finite.Vec(Support.ChildObjectsFiber<7n,Candidate.Objects(k),Core.core_family(7n,Source.core_for(g)),
      Candidate.config(k,which),Source.d1(),Candidate.obj_ctx(k)>,q),
    ex: &j: Index.At(k) ->
      {Support.child_objects_obj(7n,Candidate.Objects(k),Core.core_family(7n,Source.core_for(g)),
         Candidate.config(k,which),Source.d1(),Candidate.obj_ctx(k),w) == Inr{j} : Candidate.Objects(k)},
    rec: Batch.ForwardAt(Unit,Unit,
      Support.ChildObjectsFiber<7n,Candidate.Objects(k),Core.core_family(7n,Source.core_for(g)),
        Candidate.config(k,which),Source.d1(),Candidate.obj_ctx(k)>,
      Index.At(k),
      Embedding.point(Support.ChildObjectsFiber<7n,Candidate.Objects(k),Core.core_family(7n,Source.core_for(g)),
        Candidate.config(k,which),Source.d1(),Candidate.obj_ctx(k)>),
      Embedding.point(Index.At(k)),
      counted_iso_code(g,k,which),q,wt)) ->
    Batch.ForwardAt(Unit,Unit,
      Support.ChildObjectsFiber<7n,Candidate.Objects(k),Core.core_family(7n,Source.core_for(g)),
        Candidate.config(k,which),Source.d1(),Candidate.obj_ctx(k)>,
      Index.At(k),
      Embedding.point(Support.ChildObjectsFiber<7n,Candidate.Objects(k),Core.core_family(7n,Source.core_for(g)),
        Candidate.config(k,which),Source.d1(),Candidate.obj_ctx(k)>),
      Embedding.point(Index.At(k)),
      counted_iso_code(g,k,which),1n+q,Finite.Cell{w,wt}):
  match ex:
    case (+j,hj):
      match rec:
        case (+js,rels):
          (Finite.Cell{j,js},
           Finite.Cell{Iso.Rel{Iso.Witness{hj},Ends.Ends{{==},{==}}},rels})

def counted_forth_batch(+g: Maybe<&2,Syntax.GroupCard>, +k: Nat, +which: Finite.Vec(Index.At(3n),k),
    +len: Nat,
    +ws: Finite.Vec(Support.ChildObjectsFiber<7n,Candidate.Objects(k),Core.core_family(7n,Source.core_for(g)),
      Candidate.config(k,which),Source.d1(),Candidate.obj_ctx(k)>,len)) ->
    Batch.ForwardAt(Unit,Unit,
      Support.ChildObjectsFiber<7n,Candidate.Objects(k),Core.core_family(7n,Source.core_for(g)),
        Candidate.config(k,which),Source.d1(),Candidate.obj_ctx(k)>,
      Index.At(k),
      Embedding.point(Support.ChildObjectsFiber<7n,Candidate.Objects(k),Core.core_family(7n,Source.core_for(g)),
        Candidate.config(k,which),Source.d1(),Candidate.obj_ctx(k)>),
      Embedding.point(Index.At(k)),
      counted_iso_code(g,k,which),len,ws):
  match len:
    case 0n: (Unit{},Unit{})
    case 1n+q:
      match ws:
        case Finite.Cell{w,wt}:
          counted_forth_step(g,k,which,q,w,wt,
            child_witness_extract_idx(g,k,which,w),
            counted_forth_batch(g,k,which,q,wt))

def counted_back_step(+g: Maybe<&2,Syntax.GroupCard>, +k: Nat, +which: Finite.Vec(Index.At(3n),k), +q: Nat,
    +j: Index.At(k), +jt: Finite.Vec(Index.At(k),q),
    ex: &w: Support.ChildObjectsFiber<7n,Candidate.Objects(k),Core.core_family(7n,Source.core_for(g)),
       Candidate.config(k,which),Source.d1(),Candidate.obj_ctx(k)> ->
      {Support.child_objects_obj(7n,Candidate.Objects(k),Core.core_family(7n,Source.core_for(g)),
         Candidate.config(k,which),Source.d1(),Candidate.obj_ctx(k),w) == Inr{j} : Candidate.Objects(k)},
    rec: Batch.BackwardAt(Unit,Unit,
      Support.ChildObjectsFiber<7n,Candidate.Objects(k),Core.core_family(7n,Source.core_for(g)),
        Candidate.config(k,which),Source.d1(),Candidate.obj_ctx(k)>,
      Index.At(k),
      Embedding.point(Support.ChildObjectsFiber<7n,Candidate.Objects(k),Core.core_family(7n,Source.core_for(g)),
        Candidate.config(k,which),Source.d1(),Candidate.obj_ctx(k)>),
      Embedding.point(Index.At(k)),
      counted_iso_code(g,k,which),q,jt)) ->
    Batch.BackwardAt(Unit,Unit,
      Support.ChildObjectsFiber<7n,Candidate.Objects(k),Core.core_family(7n,Source.core_for(g)),
        Candidate.config(k,which),Source.d1(),Candidate.obj_ctx(k)>,
      Index.At(k),
      Embedding.point(Support.ChildObjectsFiber<7n,Candidate.Objects(k),Core.core_family(7n,Source.core_for(g)),
        Candidate.config(k,which),Source.d1(),Candidate.obj_ctx(k)>),
      Embedding.point(Index.At(k)),
      counted_iso_code(g,k,which),1n+q,Finite.Cell{j,jt}):
  match ex:
    case (+w,hw):
      match rec:
        case (+ws,rels):
          (Finite.Cell{w,ws},
           Finite.Cell{Iso.Rel{Iso.Witness{hw},Ends.Ends{{==},{==}}},rels})

def counted_back_batch(+g: Maybe<&2,Syntax.GroupCard>, +k: Nat, +which: Finite.Vec(Index.At(3n),k),
    +len: Nat, +js: Finite.Vec(Index.At(k),len)) ->
    Batch.BackwardAt(Unit,Unit,
      Support.ChildObjectsFiber<7n,Candidate.Objects(k),Core.core_family(7n,Source.core_for(g)),
        Candidate.config(k,which),Source.d1(),Candidate.obj_ctx(k)>,
      Index.At(k),
      Embedding.point(Support.ChildObjectsFiber<7n,Candidate.Objects(k),Core.core_family(7n,Source.core_for(g)),
        Candidate.config(k,which),Source.d1(),Candidate.obj_ctx(k)>),
      Embedding.point(Index.At(k)),
      counted_iso_code(g,k,which),len,js):
  match len:
    case 0n: (Unit{},Unit{})
    case 1n+q:
      match js:
        case Finite.Cell{j,jt}:
          counted_back_step(g,k,which,q,j,jt,
            idx_to_child_witness(g,k,which,j),
            counted_back_batch(g,k,which,q,jt))

def counted_rel_out(+g: Maybe<&2,Syntax.GroupCard>, +k: Nat, +which: Finite.Vec(Index.At(3n),k),
    +w1: Support.ChildObjectsFiber<7n,Candidate.Objects(k),Core.core_family(7n,Source.core_for(g)),
      Candidate.config(k,which),Source.d1(),Candidate.obj_ctx(k)>,
    +w2: Support.ChildObjectsFiber<7n,Candidate.Objects(k),Core.core_family(7n,Source.core_for(g)),
      Candidate.config(k,which),Source.d1(),Candidate.obj_ctx(k)>,
    +j1: Index.At(k), +j2: Index.At(k),
    same: {Support.child_objects_obj(7n,Candidate.Objects(k),Core.core_family(7n,Source.core_for(g)),
             Candidate.config(k,which),Source.d1(),Candidate.obj_ctx(k),w1) ==
           Support.child_objects_obj(7n,Candidate.Objects(k),Core.core_family(7n,Source.core_for(g)),
             Candidate.config(k,which),Source.d1(),Candidate.obj_ctx(k),w2) : Candidate.Objects(k)},
    r1: Iso.Rel<Unit,Unit,
      Support.ChildObjectsFiber<7n,Candidate.Objects(k),Core.core_family(7n,Source.core_for(g)),
        Candidate.config(k,which),Source.d1(),Candidate.obj_ctx(k)>,
      Index.At(k),
      Embedding.point(Support.ChildObjectsFiber<7n,Candidate.Objects(k),Core.core_family(7n,Source.core_for(g)),
        Candidate.config(k,which),Source.d1(),Candidate.obj_ctx(k)>),
      Embedding.point(Index.At(k)),
      counted_iso_code(g,k,which),w1,j1>,
    r2: Iso.Rel<Unit,Unit,
      Support.ChildObjectsFiber<7n,Candidate.Objects(k),Core.core_family(7n,Source.core_for(g)),
        Candidate.config(k,which),Source.d1(),Candidate.obj_ctx(k)>,
      Index.At(k),
      Embedding.point(Support.ChildObjectsFiber<7n,Candidate.Objects(k),Core.core_family(7n,Source.core_for(g)),
        Candidate.config(k,which),Source.d1(),Candidate.obj_ctx(k)>),
      Embedding.point(Index.At(k)),
      counted_iso_code(g,k,which),w2,j2>) ->
    {j1 == j2 : Index.At(k)}:
  match r1:
    case Iso.Rel{Iso.Witness{e1},ends1}:
      match r2:
        case Iso.Rel{Iso.Witness{e2},ends2}:
          +u1: Candidate.Objects(k) =
            Support.child_objects_obj(7n,Candidate.Objects(k),Core.core_family(7n,Source.core_for(g)),
              Candidate.config(k,which),Source.d1(),Candidate.obj_ctx(k),w1)
          +u2: Candidate.Objects(k) =
            Support.child_objects_obj(7n,Candidate.Objects(k),Core.core_family(7n,Source.core_for(g)),
              Candidate.config(k,which),Source.d1(),Candidate.obj_ctx(k),w2)
          inr_inj(k,j1,j2,
            Equal.trans(Candidate.Objects(k),Inr{j1},u1,Inr{j2},
              Equal.sym(Candidate.Objects(k),u1,Inr{j1},e1),
              Equal.trans(Candidate.Objects(k),u1,u2,Inr{j2},same,e2)))

def counted_rel_into(+g: Maybe<&2,Syntax.GroupCard>, +k: Nat, +which: Finite.Vec(Index.At(3n),k),
    +w1: Support.ChildObjectsFiber<7n,Candidate.Objects(k),Core.core_family(7n,Source.core_for(g)),
      Candidate.config(k,which),Source.d1(),Candidate.obj_ctx(k)>,
    +w2: Support.ChildObjectsFiber<7n,Candidate.Objects(k),Core.core_family(7n,Source.core_for(g)),
      Candidate.config(k,which),Source.d1(),Candidate.obj_ctx(k)>,
    +j1: Index.At(k), +j2: Index.At(k),
    same: {j1 == j2 : Index.At(k)},
    r1: Iso.Rel<Unit,Unit,
      Support.ChildObjectsFiber<7n,Candidate.Objects(k),Core.core_family(7n,Source.core_for(g)),
        Candidate.config(k,which),Source.d1(),Candidate.obj_ctx(k)>,
      Index.At(k),
      Embedding.point(Support.ChildObjectsFiber<7n,Candidate.Objects(k),Core.core_family(7n,Source.core_for(g)),
        Candidate.config(k,which),Source.d1(),Candidate.obj_ctx(k)>),
      Embedding.point(Index.At(k)),
      counted_iso_code(g,k,which),w1,j1>,
    r2: Iso.Rel<Unit,Unit,
      Support.ChildObjectsFiber<7n,Candidate.Objects(k),Core.core_family(7n,Source.core_for(g)),
        Candidate.config(k,which),Source.d1(),Candidate.obj_ctx(k)>,
      Index.At(k),
      Embedding.point(Support.ChildObjectsFiber<7n,Candidate.Objects(k),Core.core_family(7n,Source.core_for(g)),
        Candidate.config(k,which),Source.d1(),Candidate.obj_ctx(k)>),
      Embedding.point(Index.At(k)),
      counted_iso_code(g,k,which),w2,j2>) ->
    {Support.child_objects_obj(7n,Candidate.Objects(k),Core.core_family(7n,Source.core_for(g)),
       Candidate.config(k,which),Source.d1(),Candidate.obj_ctx(k),w1) ==
     Support.child_objects_obj(7n,Candidate.Objects(k),Core.core_family(7n,Source.core_for(g)),
       Candidate.config(k,which),Source.d1(),Candidate.obj_ctx(k),w2) : Candidate.Objects(k)}:
  match r1:
    case Iso.Rel{Iso.Witness{e1},ends1}:
      match r2:
        case Iso.Rel{Iso.Witness{e2},ends2}:
          +u1: Candidate.Objects(k) =
            Support.child_objects_obj(7n,Candidate.Objects(k),Core.core_family(7n,Source.core_for(g)),
              Candidate.config(k,which),Source.d1(),Candidate.obj_ctx(k),w1)
          +u2: Candidate.Objects(k) =
            Support.child_objects_obj(7n,Candidate.Objects(k),Core.core_family(7n,Source.core_for(g)),
              Candidate.config(k,which),Source.d1(),Candidate.obj_ctx(k),w2)
          Equal.trans(Candidate.Objects(k),u1,Inr{j1},u2,e1,
            Equal.trans(Candidate.Objects(k),Inr{j1},Inr{j2},u2,
              Equal.cong(Index.At(k),Candidate.Objects(k),Candidate.obj_child(k),j1,j2,same),
              Equal.sym(Candidate.Objects(k),u2,Inr{j2},e2)))

def counted_batched_iso(+g: Maybe<&2,Syntax.GroupCard>, +k: Nat, +which: Finite.Vec(Index.At(3n),k)) ->
    BatchedIso.Iso<Unit,Unit,
      Support.ChildObjectsFiber<7n,Candidate.Objects(k),Core.core_family(7n,Source.core_for(g)),
        Candidate.config(k,which),Source.d1(),Candidate.obj_ctx(k)>,
      Index.At(k),Candidate.Objects(k),Index.At(k),
      Embedding.point(Support.ChildObjectsFiber<7n,Candidate.Objects(k),Core.core_family(7n,Source.core_for(g)),
        Candidate.config(k,which),Source.d1(),Candidate.obj_ctx(k)>),
      Embedding.point(Index.At(k)),
      Support.child_objects_key(7n,Candidate.Objects(k),Core.core_family(7n,Source.core_for(g)),
        Candidate.config(k,which),Source.d1(),Candidate.obj_ctx(k)),
      Fn.identity(Index.At(k))>:
  BatchedIso.Iso{
    counted_iso_code(g,k,which),
    len => ws => counted_forth_batch(g,k,which,len,ws),
    len => js => counted_back_batch(g,k,which,len,js),
    w1 => w2 => j1 => j2 => same => r1 => r2 => counted_rel_out(g,k,which,w1,w2,j1,j2,same,r1,r2),
    w1 => w2 => j1 => j2 => same => r1 => r2 => counted_rel_into(g,k,which,w1,w2,j1,j2,same,r1,r2)
  }

def holds_count_to(+g: Maybe<&2,Syntax.GroupCard>, +k: Nat, +which: Finite.Vec(Index.At(3n),k),
    holds: Support.Holds(7n,Candidate.Objects(k),Core.core_family(7n,Source.core_for(g)),
      Candidate.config(k,which),Source.d1())) ->
    AbstractMultiplicity.CountInRange(Defaults.group_range(Source.get_or_xor(g)),k):
  Semantics.finite_bounds_to(7n,Candidate.Objects(k),Source.core_for(g),Candidate.config(k,which),
    Source.d1(),holds,Candidate.obj_ctx(k),k,
    counted_batched_iso(g,k,which),counted_batched_iso(g,k,which),
    singleton_member(Candidate.Objects(k),Candidate.obj_ctx(k)))

def cast_group_in_range_x(+n: Nat, -U: Data, +fam: Family.Code<Index.At(n)>,
    +s: Structural.Configuration<n,U>, +p: Index.At(n), -x1: U, -x2: U,
    ex: {x1 == x2 : U},
    gbox: Support.GroupInRange(Index.At(n),Support.ChildObjectsFiber<n,U,fam,s,p,x1>,U,fam,p,
      Support.child_objects_key(n,U,fam,s,p,x1))) ->
    Support.GroupInRange(Index.At(n),Support.ChildObjectsFiber<n,U,fam,s,p,x2>,U,fam,p,
      Support.child_objects_key(n,U,fam,s,p,x2)):
  %ex : Support.GroupInRange(Index.At(n),Support.ChildObjectsFiber<n,U,fam,s,p,_>,U,fam,p,
    Support.child_objects_key(n,U,fam,s,p,_))
  gbox

def holds_count_of(+g: Maybe<&2,Syntax.GroupCard>, +k: Nat, +which: Finite.Vec(Index.At(3n),k),
    cnt: @+u: Unit -> AbstractMultiplicity.CountInRange(Defaults.group_range(Source.get_or_xor(g)),k)) ->
    Support.Holds(7n,Candidate.Objects(k),Core.core_family(7n,Source.core_for(g)),
      Candidate.config(k,which),Source.d1()):
  x => hx =>
    cast_group_in_range_x(7n,Candidate.Objects(k),Core.core_family(7n,Source.core_for(g)),
      Candidate.config(k,which),Source.d1(),Candidate.obj_ctx(k),x,
      singleton_member_eq(Candidate.Objects(k),Candidate.obj_ctx(k),x,hx),
      Semantics.finite_bounds_at_of(7n,Candidate.Objects(k),Source.core_for(g),Candidate.config(k,which),
        Source.d1(),Candidate.obj_ctx(k),k,
        counted_batched_iso(g,k,which),counted_batched_iso(g,k,which),cnt(Unit{})))

# Polymorphic Holds transport between two row-equal Family.Code presentations (Core <-> CompileFamily).
def child_fiber_cast_fam_one_pair(+n: Nat, -U: Data, +fam1: Family.Code<Index.At(n)>, +fam2: Family.Code<Index.At(n)>,
    +s: Structural.Configuration<n,U>, +p: Index.At(n), +x: U,
    anc_cast: @+a: Index.At(n) -> Support.Ancestor<Index.At(n),fam1,p,a> -> Support.Ancestor<Index.At(n),fam2,p,a>,
    par_cast: @+c: Index.At(n) -> @+a: Index.At(n) ->
      Family.ParentAt(Index.At(n),fam1,c,Some{a}) -> Family.ParentAt(Index.At(n),fam2,c,Some{a}),
    +w: Support.ChildObjectsFiber<n,U,fam1,s,p,x>) ->
    (&w2: Support.ChildObjectsFiber<n,U,fam2,s,p,x> ->
      {Support.child_objects_obj(n,U,fam1,s,p,x,w) ==
       Support.child_objects_obj(n,U,fam2,s,p,x,w2) : U}):
  match w:
    case Support.ChildObjectWitness{a,ha,c,pe,y,hcont}:
      +a: Index.At(n) = a
      +c: Index.At(n) = c
      (Support.ChildObjectWitness{a,anc_cast(a,ha),c,par_cast(c,a,pe),y,hcont},{==})

def child_fiber_fam_iso_code(+n: Nat, -U: Data, +fam1: Family.Code<Index.At(n)>, +fam2: Family.Code<Index.At(n)>,
    +s: Structural.Configuration<n,U>, +p: Index.At(n), +x: U) ->
    Iso.Code<Support.ChildObjectsFiber<n,U,fam1,s,p,x>,Support.ChildObjectsFiber<n,U,fam2,s,p,x>>:
  Iso.Code{w1 => w2 =>
    {Support.child_objects_obj(n,U,fam1,s,p,x,w1) ==
     Support.child_objects_obj(n,U,fam2,s,p,x,w2) : U}}

def child_fiber_cast_fam_batch_step(+n: Nat, -U: Data, +fam1: Family.Code<Index.At(n)>, +fam2: Family.Code<Index.At(n)>,
    +s: Structural.Configuration<n,U>, +p: Index.At(n), +x: U, +q: Nat,
    +w: Support.ChildObjectsFiber<n,U,fam1,s,p,x>,
    +wt: Finite.Vec(Support.ChildObjectsFiber<n,U,fam1,s,p,x>,q),
    pair: &w2: Support.ChildObjectsFiber<n,U,fam2,s,p,x> ->
      {Support.child_objects_obj(n,U,fam1,s,p,x,w) ==
       Support.child_objects_obj(n,U,fam2,s,p,x,w2) : U},
    rec: Batch.ForwardAt(Unit,Unit,
      Support.ChildObjectsFiber<n,U,fam1,s,p,x>,Support.ChildObjectsFiber<n,U,fam2,s,p,x>,
      Embedding.point(Support.ChildObjectsFiber<n,U,fam1,s,p,x>),
      Embedding.point(Support.ChildObjectsFiber<n,U,fam2,s,p,x>),
      child_fiber_fam_iso_code(n,U,fam1,fam2,s,p,x),q,wt)) ->
    Batch.ForwardAt(Unit,Unit,
      Support.ChildObjectsFiber<n,U,fam1,s,p,x>,Support.ChildObjectsFiber<n,U,fam2,s,p,x>,
      Embedding.point(Support.ChildObjectsFiber<n,U,fam1,s,p,x>),
      Embedding.point(Support.ChildObjectsFiber<n,U,fam2,s,p,x>),
      child_fiber_fam_iso_code(n,U,fam1,fam2,s,p,x),1n+q,Finite.Cell{w,wt}):
  match pair:
    case (w2,keq):
      match rec:
        case (ys,rels):
          (Finite.Cell{w2,ys},
           Finite.Cell{
             Iso.Rel{
               Iso.Witness{keq},
               Ends.Ends{{==},{==}}},
             rels})

def child_fiber_cast_fam_batch_go(+n: Nat, -U: Data, +fam1: Family.Code<Index.At(n)>, +fam2: Family.Code<Index.At(n)>,
    +s: Structural.Configuration<n,U>, +p: Index.At(n), +x: U,
    +len: Nat, +ws: Finite.Vec(Support.ChildObjectsFiber<n,U,fam1,s,p,x>,len),
    ac1: Structural.Copies(len,@+a: Index.At(n) -> Support.Ancestor<Index.At(n),fam1,p,a> -> Support.Ancestor<Index.At(n),fam2,p,a>),
    pc1: Structural.Copies(len,@+c: Index.At(n) -> @+a: Index.At(n) ->
      Family.ParentAt(Index.At(n),fam1,c,Some{a}) -> Family.ParentAt(Index.At(n),fam2,c,Some{a}))) ->
    Batch.ForwardAt(Unit,Unit,
      Support.ChildObjectsFiber<n,U,fam1,s,p,x>,Support.ChildObjectsFiber<n,U,fam2,s,p,x>,
      Embedding.point(Support.ChildObjectsFiber<n,U,fam1,s,p,x>),
      Embedding.point(Support.ChildObjectsFiber<n,U,fam2,s,p,x>),
      child_fiber_fam_iso_code(n,U,fam1,fam2,s,p,x),len,ws):
  match len:
    case 0n: (Unit{},Unit{})
    case 1n+q:
      match ws:
        case Finite.Cell{w,wt}:
          match ac1:
            case (a1,at1):
              match pc1:
                case (p1,pt1):
                  child_fiber_cast_fam_batch_step(n,U,fam1,fam2,s,p,x,q,w,wt,
                    child_fiber_cast_fam_one_pair(n,U,fam1,fam2,s,p,x,a1,p1,w),
                    child_fiber_cast_fam_batch_go(n,U,fam1,fam2,s,p,x,q,wt,at1,pt1))

def child_fiber_cast_fam_embedding(+n: Nat, -U: Data, +fam1: Family.Code<Index.At(n)>, +fam2: Family.Code<Index.At(n)>,
    +s: Structural.Configuration<n,U>, +p: Index.At(n), +x: U,
    make_ac1: @+k: Nat -> Structural.Copies(k,@+a: Index.At(n) -> Support.Ancestor<Index.At(n),fam1,p,a> -> Support.Ancestor<Index.At(n),fam2,p,a>),
    make_pc1: @+k: Nat -> Structural.Copies(k,@+c: Index.At(n) -> @+a: Index.At(n) ->
      Family.ParentAt(Index.At(n),fam1,c,Some{a}) -> Family.ParentAt(Index.At(n),fam2,c,Some{a}))) ->
    Embedding.Embedding<
      Support.ChildObjectsFiber<n,U,fam1,s,p,x>,
      Support.ChildObjectsFiber<n,U,fam2,s,p,x>,
      U,U,
      Support.child_objects_key(n,U,fam1,s,p,x),
      Support.child_objects_key(n,U,fam2,s,p,x)>:
  Embedding.Embedding{
    child_fiber_fam_iso_code(n,U,fam1,fam2,s,p,x),
    len => ws => child_fiber_cast_fam_batch_go(n,U,fam1,fam2,s,p,x,len,ws,
      make_ac1(len),make_pc1(len)),
    w1 => w2 => y1 => y2 => same => r1 => r2 =>
      Semantics.same_key_rel_out(
        Support.ChildObjectsFiber<n,U,fam1,s,p,x>,
        Support.ChildObjectsFiber<n,U,fam2,s,p,x>,
        U,
        Support.child_objects_key(n,U,fam1,s,p,x),
        Support.child_objects_key(n,U,fam2,s,p,x),
        w1,w2,y1,y2,same,r1,r2),
    w1 => w2 => y1 => y2 => same => r1 => r2 =>
      Semantics.same_key_rel_into(
        Support.ChildObjectsFiber<n,U,fam1,s,p,x>,
        Support.ChildObjectsFiber<n,U,fam2,s,p,x>,
        U,
        Support.child_objects_key(n,U,fam1,s,p,x),
        Support.child_objects_key(n,U,fam2,s,p,x),
        w1,w2,y1,y2,same,r1,r2)
  }

def core_parent_to_ast(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +c: Occurrence.At(ast), +a: Occurrence.At(ast),
    pe: {Core.row_parent(Core.entry_count(ast),Core.erase_code(ast,rf),c) == Some{a} : Maybe<&2,Occurrence.At(ast)>}) ->
    Family.ParentAt(Occurrence.At(ast),CompileFamily.family_code(ast,rf),c,Some{a}):
  Equal.trans(Maybe<&2,Occurrence.At(ast)>,
    Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c)),
    Core.row_parent(Core.entry_count(ast),Core.erase_code(ast,rf),c),
    Some{a},
    Equal.cong(Family.Row<Occurrence.At(ast)>,Maybe<&2,Occurrence.At(ast)>,Family.parent(Occurrence.At(ast)),
      CompileFamily.row_at(ast,c),
      Core.row_at(Core.entry_count(ast),Core.erase_code(ast,rf),c),
      Equal.sym(Family.Row<Occurrence.At(ast)>,
        Core.row_at(Core.entry_count(ast),Core.erase_code(ast,rf),c),
        CompileFamily.row_at(ast,c),
        Core.erase_row_eq(ast,rf,c))),
    pe)

def make_core_to_ast_anc_copies(+ast: Traversal.AST, +rf: Occurrence.At(ast), +p: Occurrence.At(ast), +k: Nat) ->
    Structural.Copies(k,
      @+a: Occurrence.At(ast) ->
        Support.Ancestor<Occurrence.At(ast),Core.core_family(Core.entry_count(ast),Core.erase_code(ast,rf)),p,a> ->
        Support.Ancestor<Occurrence.At(ast),CompileFamily.family_code(ast,rf),p,a>):
  match k:
    case 0n: Unit{}
    case 1n+q:
      (a => ha => Semantics.core_anc_to_ast(ast,rf,p,a,ha),
       make_core_to_ast_anc_copies(ast,rf,p,q))

def make_ast_to_core_anc_copies(+ast: Traversal.AST, +rf: Occurrence.At(ast), +p: Occurrence.At(ast), +k: Nat) ->
    Structural.Copies(k,
      @+a: Occurrence.At(ast) ->
        Support.Ancestor<Occurrence.At(ast),CompileFamily.family_code(ast,rf),p,a> ->
        Support.Ancestor<Occurrence.At(ast),Core.core_family(Core.entry_count(ast),Core.erase_code(ast,rf)),p,a>):
  match k:
    case 0n: Unit{}
    case 1n+q:
      (a => ha => Semantics.ast_anc_to_core(ast,rf,p,a,ha),
       make_ast_to_core_anc_copies(ast,rf,p,q))

def make_core_to_ast_par_copies(+ast: Traversal.AST, +rf: Occurrence.At(ast), +k: Nat) ->
    Structural.Copies(k,
      @+c: Occurrence.At(ast) -> @+a: Occurrence.At(ast) ->
        Family.ParentAt(Occurrence.At(ast),Core.core_family(Core.entry_count(ast),Core.erase_code(ast,rf)),c,Some{a}) ->
        Family.ParentAt(Occurrence.At(ast),CompileFamily.family_code(ast,rf),c,Some{a})):
  match k:
    case 0n: Unit{}
    case 1n+q:
      (c => a => pe => core_parent_to_ast(ast,rf,c,a,pe),
       make_core_to_ast_par_copies(ast,rf,q))

def group_in_range_cast_fam_gen(+n: Nat, -H1: Data, -H2: Data, -U: Data,
    +fam1: Family.Code<Index.At(n)>, +fam2: Family.Code<Index.At(n)>, +p: Index.At(n),
    +row_p: Family.Row<Index.At(n)>,
    +hrow1: Semantics.RowAt(Index.At(n),fam1,p,row_p),
    +hrow2: Semantics.RowAt(Index.At(n),fam2,p,row_p),
    +key1: Fn.Code<H1,U>, +key2: Fn.Code<H2,U>,
    emb12: Embedding.Embedding<H1,H2,U,U,key1,key2>,
    emb21: Embedding.Embedding<H2,H1,U,U,key2,key1>,
    gbox: Support.GroupInRange(Index.At(n),H1,U,fam1,p,key1)) ->
    Support.GroupInRange(Index.At(n),H2,U,fam2,p,key2):
  match fam1:
    case Family.Code{r1,Fn.Code{l1}}:
      match fam2:
        case Family.Code{r2,Fn.Code{l2}}:
          match gbox:
            case Support.GroupRangeBox{bounds}:
              Support.GroupRangeBox{
                Semantics.cast_in_range_row(Index.At(n),H2,U,row_p,l2(p),key2,hrow2,
                  Range.transport(H1,H2,U,U,key1,key2,
                    Defaults.group_range(Syntax.effective_group(Family.group(Index.At(n),row_p))),
                    emb12,emb21,
                    Semantics.cast_in_range_row(Index.At(n),H1,U,l1(p),row_p,key1,
                      Equal.sym(Family.Row<Index.At(n)>,row_p,l1(p),hrow1),
                      bounds)))}

def core_holds_to_ast_holds(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<Core.entry_count(ast),U>, +p: Occurrence.At(ast),
    holds: Support.Holds(Core.entry_count(ast),U,
      Core.core_family(Core.entry_count(ast),Core.erase_code(ast,rf)),s,p)) ->
    Support.Holds(Core.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,p):
  +n: Nat = Core.entry_count(ast)
  +fam_c: Family.Code<Occurrence.At(ast)> = Core.core_family(n,Core.erase_code(ast,rf))
  +fam_a: Family.Code<Occurrence.At(ast)> = CompileFamily.family_code(ast,rf)
  x => hx =>
    group_in_range_cast_fam_gen(n,
      Support.ChildObjectsFiber<n,U,fam_c,s,p,x>,
      Support.ChildObjectsFiber<n,U,fam_a,s,p,x>,
      U,fam_c,fam_a,p,
      CompileFamily.row_at(ast,p),
      Equal.sym(Family.Row<Occurrence.At(ast)>,Core.row_at(n,Core.erase_code(ast,rf),p),CompileFamily.row_at(ast,p),
        Core.erase_row_eq(ast,rf,p)),
      {==},
      Support.child_objects_key(n,U,fam_c,s,p,x),
      Support.child_objects_key(n,U,fam_a,s,p,x),
      child_fiber_cast_fam_embedding(n,U,fam_c,fam_a,s,p,x,
        k => make_core_to_ast_anc_copies(ast,rf,p,k),
        k => make_core_to_ast_par_copies(ast,rf,k)),
      child_fiber_cast_fam_embedding(n,U,fam_a,fam_c,s,p,x,
        k => make_ast_to_core_anc_copies(ast,rf,p,k),
        k => ast_pcast_copies(ast,rf,k)),
      holds(x,hx))

def ast_holds_to_core_holds(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<Core.entry_count(ast),U>, +p: Occurrence.At(ast),
    holds: Support.Holds(Core.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,p)) ->
    Support.Holds(Core.entry_count(ast),U,
      Core.core_family(Core.entry_count(ast),Core.erase_code(ast,rf)),s,p):
  +n: Nat = Core.entry_count(ast)
  +fam_a: Family.Code<Occurrence.At(ast)> = CompileFamily.family_code(ast,rf)
  +fam_c: Family.Code<Occurrence.At(ast)> = Core.core_family(n,Core.erase_code(ast,rf))
  x => hx =>
    group_in_range_cast_fam_gen(n,
      Support.ChildObjectsFiber<n,U,fam_a,s,p,x>,
      Support.ChildObjectsFiber<n,U,fam_c,s,p,x>,
      U,fam_a,fam_c,p,
      CompileFamily.row_at(ast,p),
      {==},
      Equal.sym(Family.Row<Occurrence.At(ast)>,Core.row_at(n,Core.erase_code(ast,rf),p),CompileFamily.row_at(ast,p),
        Core.erase_row_eq(ast,rf,p)),
      Support.child_objects_key(n,U,fam_a,s,p,x),
      Support.child_objects_key(n,U,fam_c,s,p,x),
      child_fiber_cast_fam_embedding(n,U,fam_a,fam_c,s,p,x,
        k => make_ast_to_core_anc_copies(ast,rf,p,k),
        k => ast_pcast_copies(ast,rf,k)),
      child_fiber_cast_fam_embedding(n,U,fam_c,fam_a,s,p,x,
        k => make_core_to_ast_anc_copies(ast,rf,p,k),
        k => make_core_to_ast_par_copies(ast,rf,k)),
      holds(x,hx))

# Parametric compiled & descended/glued group satisfaction <-> CountInRange(g, k)!
def compiled_count_of(+g: Maybe<&2,Syntax.GroupCard>, +k: Nat, +which: Finite.Vec(Index.At(3n),k),
    cnt: @+u: Unit -> AbstractMultiplicity.CountInRange(Defaults.group_range(Source.get_or_xor(g)),k)) ->
    FormulaSatisfaction.At(
      Groups.GroupSymbols(Source.ast(g),Source.d0()),
      Groups.GroupVocabVertices(Source.ast(g),Source.d0(),Source.attachments_for(g)),
      Groups.GroupVocabEdges(Source.ast(g),Source.d0(),Source.attachments_for(g)),
      Occurrence.At(Source.ast(g)),
      FamOcc.MapId<Occurrence.At(Source.ast(g)),CompileFamily.family_code(Source.ast(g),Source.d0())>,
      Vertex.Code<Candidate.Objects(k)>,Arrow.Code<Candidate.Objects(k)>,
      Groups.group_meaning(Source.ast(g),Source.d0(),Source.attachments_for(g),Candidate.Objects(k),authored7(g,Candidate.Objects(k))),
      Bridge.interpret_ast_code(Source.ast(g),Source.d0(),Candidate.Objects(k),Candidate.config(k,which)),
      Groups.generated_group(Source.ast(g),Source.d0(),Source.attachments_for(g),Source.parent_gid(g))):
  Semantics.generated_group_of(Source.ast(g),Source.d0(),Source.attachments_for(g),
    Candidate.Objects(k),authored7(g,Candidate.Objects(k)),
    Candidate.config(k,which),Source.parent_gid(g),
    config_ast_bct(g,k,which),
    core_holds_to_ast_holds(Source.ast(g),Source.d0(),Candidate.Objects(k),Candidate.config(k,which),Source.d1(),
      holds_count_of(g,k,which,cnt)))

def glued_count_of(+g: Maybe<&2,Syntax.GroupCard>, +k: Nat, +which: Finite.Vec(Index.At(3n),k),
    cnt: @+u: Unit -> AbstractMultiplicity.CountInRange(Defaults.group_range(Source.get_or_xor(g)),k)) ->
    FormulaSatisfaction.At(
      Groups.GroupSymbols(Source.ast(g),Source.d0()),
      Groups.GroupVocabVertices(Source.ast(g),Source.d0(),Source.attachments_for(g)),
      Groups.GroupVocabEdges(Source.ast(g),Source.d0(),Source.attachments_for(g)),
      Occurrence.At(Source.ast(g)),
      FamOcc.MapId<Occurrence.At(Source.ast(g)),CompileFamily.family_code(Source.ast(g),Source.d0())>,
      Vertex.Code<Candidate.Objects(k)>,Arrow.Code<Candidate.Objects(k)>,
      Groups.group_meaning(Source.ast(g),Source.d0(),Source.attachments_for(g),Candidate.Objects(k),authored7(g,Candidate.Objects(k))),
      Semantics.descend_groups(Source.ast(g),Source.d0(),Candidate.Objects(k),Candidate.config(k,which)),
      Formula.translate(
        Groups.GroupSymbols(Source.ast(g),Source.d0()),
        Groups.GroupVocabVertices(Source.ast(g),Source.d0(),Source.attachments_for(g)),
        Groups.GroupVocabEdges(Source.ast(g),Source.d0(),Source.attachments_for(g)),
        Occurrence.At(Source.ast(g)),
        FamOcc.MapId<Occurrence.At(Source.ast(g)),CompileFamily.family_code(Source.ast(g),Source.d0())>,
        Occurrence.At(Source.ast(g)),
        FamOcc.MapId<Occurrence.At(Source.ast(g)),CompileFamily.family_code(Source.ast(g),Source.d0())>,
        Groups.generated_group(Source.ast(g),Source.d0(),Source.attachments_for(g),Source.parent_gid(g)),
        Groups.group_label(Source.ast(g),Source.d0()))):
  Semantics.descended_group_of(Source.ast(g),Source.d0(),Source.attachments_for(g),
    Candidate.Objects(k),authored7(g,Candidate.Objects(k)),
    Candidate.config(k,which),Source.parent_gid(g),
    config_ast_bct(g,k,which),
    core_holds_to_ast_holds(Source.ast(g),Source.d0(),Candidate.Objects(k),Candidate.config(k,which),Source.d1(),
      holds_count_of(g,k,which,cnt)))

def compiled_cert_count_to(+g: Maybe<&2,Syntax.GroupCard>, +k: Nat, +which: Finite.Vec(Index.At(3n),k),
    cert: Semantics.Certificate<Occurrence.At(Source.ast(g)),Candidate.Objects(k),
      CompileFamily.family_code(Source.ast(g),Source.d0()),Source.parent_gid(g),
      Semantics.ast_group_diagram(Source.ast(g),Source.d0(),Candidate.Objects(k),Candidate.config(k,which),Source.d1())>) ->
    AbstractMultiplicity.CountInRange(Defaults.group_range(Source.get_or_xor(g)),k):
  holds_count_to(g,k,which,
    ast_holds_to_core_holds(Source.ast(g),Source.d0(),Candidate.Objects(k),Candidate.config(k,which),Source.d1(),
      Semantics.generated_group_cert_to(Source.ast(g),Source.d0(),Candidate.Objects(k),
        Candidate.config(k,which),Source.parent_gid(g),config_ast_bct(g,k,which),cert)))

def glued_cert_count_to(+g: Maybe<&2,Syntax.GroupCard>, +k: Nat, +which: Finite.Vec(Index.At(3n),k),
    cert: Semantics.Certificate<Occurrence.At(Source.ast(g)),Candidate.Objects(k),
      CompileFamily.family_code(Source.ast(g),Source.d0()),Source.parent_gid(g),
      Semantics.glued_group_diagram(Source.ast(g),Source.d0(),Candidate.Objects(k),
        Semantics.descend_groups(Source.ast(g),Source.d0(),Candidate.Objects(k),Candidate.config(k,which)),
        Source.d1())>) ->
    AbstractMultiplicity.CountInRange(Defaults.group_range(Source.get_or_xor(g)),k):
  holds_count_to(g,k,which,
    ast_holds_to_core_holds(Source.ast(g),Source.d0(),Candidate.Objects(k),Candidate.config(k,which),Source.d1(),
      Semantics.descended_group_cert_to(Source.ast(g),Source.d0(),Candidate.Objects(k),
        Candidate.config(k,which),Source.parent_gid(g),config_ast_bct(g,k,which),cert)))

# ============================================================================
# Section 4: Concrete GroupExamples Witnesses (xor, override, 2..3, keywords,
#            shared target, multiple instances of one decl, optional 0..1)
# ============================================================================

def CompiledSat(+g: Maybe<&2,Syntax.GroupCard>, +k: Nat, +which: Finite.Vec(Index.At(3n),k)) -> Type:
  FormulaSatisfaction.At(
    Groups.GroupSymbols(Source.ast(g),Source.d0()),
    Groups.GroupVocabVertices(Source.ast(g),Source.d0(),Source.attachments_for(g)),
    Groups.GroupVocabEdges(Source.ast(g),Source.d0(),Source.attachments_for(g)),
    Occurrence.At(Source.ast(g)),
    FamOcc.MapId<Occurrence.At(Source.ast(g)),CompileFamily.family_code(Source.ast(g),Source.d0())>,
    Vertex.Code<Candidate.Objects(k)>,Arrow.Code<Candidate.Objects(k)>,
    Groups.group_meaning(Source.ast(g),Source.d0(),Source.attachments_for(g),Candidate.Objects(k),authored7(g,Candidate.Objects(k))),
    Bridge.interpret_ast_code(Source.ast(g),Source.d0(),Candidate.Objects(k),Candidate.config(k,which)),
    Groups.generated_group(Source.ast(g),Source.d0(),Source.attachments_for(g),Source.parent_gid(g)))

def GluedSat(+g: Maybe<&2,Syntax.GroupCard>, +k: Nat, +which: Finite.Vec(Index.At(3n),k)) -> Type:
  FormulaSatisfaction.At(
    Groups.GroupSymbols(Source.ast(g),Source.d0()),
    Groups.GroupVocabVertices(Source.ast(g),Source.d0(),Source.attachments_for(g)),
    Groups.GroupVocabEdges(Source.ast(g),Source.d0(),Source.attachments_for(g)),
    Occurrence.At(Source.ast(g)),
    FamOcc.MapId<Occurrence.At(Source.ast(g)),CompileFamily.family_code(Source.ast(g),Source.d0())>,
    Vertex.Code<Candidate.Objects(k)>,Arrow.Code<Candidate.Objects(k)>,
    Groups.group_meaning(Source.ast(g),Source.d0(),Source.attachments_for(g),Candidate.Objects(k),authored7(g,Candidate.Objects(k))),
    Semantics.descend_groups(Source.ast(g),Source.d0(),Candidate.Objects(k),Candidate.config(k,which)),
    Formula.translate(
      Groups.GroupSymbols(Source.ast(g),Source.d0()),
      Groups.GroupVocabVertices(Source.ast(g),Source.d0(),Source.attachments_for(g)),
      Groups.GroupVocabEdges(Source.ast(g),Source.d0(),Source.attachments_for(g)),
      Occurrence.At(Source.ast(g)),
      FamOcc.MapId<Occurrence.At(Source.ast(g)),CompileFamily.family_code(Source.ast(g),Source.d0())>,
      Occurrence.At(Source.ast(g)),
      FamOcc.MapId<Occurrence.At(Source.ast(g)),CompileFamily.family_code(Source.ast(g),Source.d0())>,
      Groups.generated_group(Source.ast(g),Source.d0(),Source.attachments_for(g),Source.parent_gid(g)),
      Groups.group_label(Source.ast(g),Source.d0())))

def GluedCert(+g: Maybe<&2,Syntax.GroupCard>, +k: Nat, +which: Finite.Vec(Index.At(3n),k)) -> Type:
  Semantics.Certificate<Occurrence.At(Source.ast(g)),Candidate.Objects(k),
    CompileFamily.family_code(Source.ast(g),Source.d0()),Source.parent_gid(g),
    Semantics.glued_group_diagram(Source.ast(g),Source.d0(),Candidate.Objects(k),
      Semantics.descend_groups(Source.ast(g),Source.d0(),Candidate.Objects(k),Candidate.config(k,which)),
      Source.d1())>

def xor_1_own_compiled() -> CompiledSat(None{},1n,Candidate.which_1_own()):
  compiled_count_of(None{},1n,Candidate.which_1_own(),u => (Unit{},Unit{}))

def xor_1_own_glued() -> GluedSat(None{},1n,Candidate.which_1_own()):
  glued_count_of(None{},1n,Candidate.which_1_own(),u => (Unit{},Unit{}))

def xor_1_inh_glued() -> GluedSat(None{},1n,Candidate.which_1_inh()):
  glued_count_of(None{},1n,Candidate.which_1_inh(),u => (Unit{},Unit{}))

def fst_empty(p: Empty & Unit) -> Empty:
  match p:
    case (e,u): e

def snd_empty(p: Unit & Empty) -> Empty:
  match p:
    case (u,e): e

def xor_0_glued_cert_rejected(cert: GluedCert(None{},0n,Candidate.which_0())) -> Empty:
  fst_empty(glued_cert_count_to(None{},0n,Candidate.which_0(),cert))

def xor_2_glued_cert_rejected(cert: GluedCert(None{},2n,Candidate.which_2_spread())) -> Empty:
  snd_empty(glued_cert_count_to(None{},2n,Candidate.which_2_spread(),cert))

def override_opt_2_glued() -> GluedSat(Some{Syntax.Opt{}},2n,Candidate.which_2_spread()):
  glued_count_of(Some{Syntax.Opt{}},2n,Candidate.which_2_spread(),u => Unit{})

def numeric_2_glued() -> GluedSat(Some{Syntax.Numeric{Source.range_2_3()}},2n,Candidate.which_2_spread()):
  glued_count_of(Some{Syntax.Numeric{Source.range_2_3()}},2n,Candidate.which_2_spread(),u => (Unit{},Unit{}))

def numeric_3_glued() -> GluedSat(Some{Syntax.Numeric{Source.range_2_3()}},3n,Candidate.which_3_spread()):
  glued_count_of(Some{Syntax.Numeric{Source.range_2_3()}},3n,Candidate.which_3_spread(),u => (Unit{},Unit{}))

def numeric_1_glued_cert_rejected(
    cert: GluedCert(Some{Syntax.Numeric{Source.range_2_3()}},1n,Candidate.which_1_own())) -> Empty:
  fst_empty(glued_cert_count_to(Some{Syntax.Numeric{Source.range_2_3()}},1n,Candidate.which_1_own(),cert))

def numeric_4_glued_cert_rejected(
    cert: GluedCert(Some{Syntax.Numeric{Source.range_2_3()}},4n,Candidate.which_4_spread())) -> Empty:
  snd_empty(glued_cert_count_to(Some{Syntax.Numeric{Source.range_2_3()}},4n,Candidate.which_4_spread(),cert))

def keyword_or_2_glued() -> GluedSat(Some{Syntax.Or{}},2n,Candidate.which_2_spread()):
  glued_count_of(Some{Syntax.Or{}},2n,Candidate.which_2_spread(),u => Unit{})

def keyword_or_0_glued_cert_rejected(cert: GluedCert(Some{Syntax.Or{}},0n,Candidate.which_0())) -> Empty:
  glued_cert_count_to(Some{Syntax.Or{}},0n,Candidate.which_0(),cert)

def keyword_mux_0_glued() -> GluedSat(Some{Syntax.Mux{}},0n,Candidate.which_0()):
  glued_count_of(Some{Syntax.Mux{}},0n,Candidate.which_0(),u => (Unit{},Unit{}))

def keyword_mux_1_glued() -> GluedSat(Some{Syntax.Mux{}},1n,Candidate.which_1_own()):
  glued_count_of(Some{Syntax.Mux{}},1n,Candidate.which_1_own(),u => (Unit{},Unit{}))

def keyword_mux_2_glued_cert_rejected(cert: GluedCert(Some{Syntax.Mux{}},2n,Candidate.which_2_spread())) -> Empty:
  snd_empty(glued_cert_count_to(Some{Syntax.Mux{}},2n,Candidate.which_2_spread(),cert))

def keyword_opt_0_glued() -> GluedSat(Some{Syntax.Opt{}},0n,Candidate.which_0()):
  glued_count_of(Some{Syntax.Opt{}},0n,Candidate.which_0(),u => Unit{})

def keyword_opt_2_glued() -> GluedSat(Some{Syntax.Opt{}},2n,Candidate.which_2_spread()):
  glued_count_of(Some{Syntax.Opt{}},2n,Candidate.which_2_spread(),u => Unit{})

def one_decl_two_objects_2_3_glued() ->
    GluedSat(Some{Syntax.Numeric{Source.range_2_3()}},2n,Candidate.which_2_same_decl()):
  glued_count_of(Some{Syntax.Numeric{Source.range_2_3()}},2n,Candidate.which_2_same_decl(),u => (Unit{},Unit{}))

def one_decl_two_objects_xor_rejected(cert: GluedCert(None{},2n,Candidate.which_2_same_decl())) -> Empty:
  snd_empty(glued_cert_count_to(None{},2n,Candidate.which_2_same_decl(),cert))

# Shared reference target (child2 Inr{0} & child3 Inr{1} both dereference to obj_target(2n)).
def shared_target_deref_c2() ->
    Structural.InDeref(7n,Candidate.Objects(2n),Candidate.config(2n,Candidate.which_2_spread()),
      Source.d2(),Inr{Candidate.i2_0()},Candidate.obj_target(2n)):
  Structural.Member{Vertex.Box{Candidate.SlotHit{Candidate.i2_0(),{==}}},{==}}

def shared_target_deref_c3() ->
    Structural.InDeref(7n,Candidate.Objects(2n),Candidate.config(2n,Candidate.which_2_spread()),
      Source.d3(),Inr{Candidate.i2_1()},Candidate.obj_target(2n)):
  Structural.Member{Vertex.Box{Candidate.SlotHit{Candidate.i2_1(),{==}}},{==}}

def is_i2_0(i: Index.At(2n)) -> Bool:
  match i:
    case Index.ZeroIndex{}: True{}
    case Index.NextIndex{r}: False{}

def shared_target_distinct_occurrences(
    bad: {Inr{Candidate.i2_0()} == Inr{Candidate.i2_1()} : Candidate.Objects(2n)}) -> Empty:
  +i_eq: {Candidate.i2_0() == Candidate.i2_1() : Index.At(2n)} =
    inr_inj(2n,Candidate.i2_0(),Candidate.i2_1(),bad)
  Logic.false_true(
    Equal.sym(Bool,True{},False{},
      Equal.cong(Index.At(2n),Bool,is_i2_0,Candidate.i2_0(),Candidate.i2_1(),i_eq)))

# Individual optional 0..1 child fibers hold on ALL THREE xor boundary cases (k = 0, 1, 2)!
def spread_contains_subsingleton_0_step(-R: Type, -y1: Candidate.Objects(0n),
    ex: &j: Index.At(0n) -> {y1 == Inr{j} : Candidate.Objects(0n)}) -> R:
  match ex:
    case (j,hj): Index.absurd(R,j)

def spread_contains_subsingleton_0(+c_slot: Index.At(3n), +c: Index.At(7n),
    +hc: {Structural.contains_at(7n,Candidate.Objects(0n),Candidate.config(0n,Candidate.which_0()),c) ==
          Candidate.slot_contains_vcode(0n,Candidate.which_0(),c_slot) :
          Vertex.Code<Pair.LinkPair<Candidate.Objects(0n),Candidate.Objects(0n)>>},
    +w1: Structural.ContainsFiber<7n,Candidate.Objects(0n),Candidate.config(0n,Candidate.which_0()),c,Candidate.obj_ctx(0n)>,
    +w2: Structural.ContainsFiber<7n,Candidate.Objects(0n),Candidate.config(0n,Candidate.which_0()),c,Candidate.obj_ctx(0n)>) ->
    Key.Same(
      Structural.ContainsFiber<7n,Candidate.Objects(0n),Candidate.config(0n,Candidate.which_0()),c,Candidate.obj_ctx(0n)>,
      Candidate.Objects(0n),
      Structural.contains_fiber_key(7n,Candidate.Objects(0n),Candidate.config(0n,Candidate.which_0()),c,Candidate.obj_ctx(0n)),
      w1,w2):
  match w1:
    case Structural.ContainsFiber{y1,m1}:
      +m1_cast: Structural.Member<Pair.LinkPair<Candidate.Objects(0n),Candidate.Objects(0n)>,
        Candidate.slot_contains_vcode(0n,Candidate.which_0(),c_slot),
        Pair.LinkPair{Candidate.obj_ctx(0n),y1}> =
        %hc : Structural.Member<Pair.LinkPair<Candidate.Objects(0n),Candidate.Objects(0n)>,_,Pair.LinkPair{Candidate.obj_ctx(0n),y1}>
        m1
      spread_contains_subsingleton_0_step(
        Key.Same(
          Structural.ContainsFiber<7n,Candidate.Objects(0n),Candidate.config(0n,Candidate.which_0()),c,Candidate.obj_ctx(0n)>,
          Candidate.Objects(0n),
          Structural.contains_fiber_key(7n,Candidate.Objects(0n),Candidate.config(0n,Candidate.which_0()),c,Candidate.obj_ctx(0n)),
          Structural.ContainsFiber{y1,m1},w2),
        y1,
        slot_contains_extract_idx(0n,Candidate.which_0(),c_slot,y1,m1_cast))

def spread_contains_subsingleton_1_step(+y1: Candidate.Objects(1n), +y2: Candidate.Objects(1n),
    ex1: &j: Index.At(1n) -> {y1 == Inr{j} : Candidate.Objects(1n)},
    ex2: &j: Index.At(1n) -> {y2 == Inr{j} : Candidate.Objects(1n)}) ->
    {y1 == y2 : Candidate.Objects(1n)}:
  match ex1:
    case (+j1,hj1):
      match ex2:
        case (+j2,hj2):
          Equal.trans(Candidate.Objects(1n),y1,Inr{j1},y2,hj1,
            Equal.trans(Candidate.Objects(1n),Inr{j1},Inr{j2},y2,
              Equal.cong(Index.At(1n),Candidate.Objects(1n),Candidate.obj_child(1n),j1,j2,idx1_eq(j1,j2)),
              Equal.sym(Candidate.Objects(1n),y2,Inr{j2},hj2)))

def spread_contains_subsingleton_1(+c_slot: Index.At(3n), +c: Index.At(7n),
    +hc: {Structural.contains_at(7n,Candidate.Objects(1n),Candidate.config(1n,Candidate.which_1_own()),c) ==
          Candidate.slot_contains_vcode(1n,Candidate.which_1_own(),c_slot) :
          Vertex.Code<Pair.LinkPair<Candidate.Objects(1n),Candidate.Objects(1n)>>},
    +w1: Structural.ContainsFiber<7n,Candidate.Objects(1n),Candidate.config(1n,Candidate.which_1_own()),c,Candidate.obj_ctx(1n)>,
    +w2: Structural.ContainsFiber<7n,Candidate.Objects(1n),Candidate.config(1n,Candidate.which_1_own()),c,Candidate.obj_ctx(1n)>) ->
    Key.Same(
      Structural.ContainsFiber<7n,Candidate.Objects(1n),Candidate.config(1n,Candidate.which_1_own()),c,Candidate.obj_ctx(1n)>,
      Candidate.Objects(1n),
      Structural.contains_fiber_key(7n,Candidate.Objects(1n),Candidate.config(1n,Candidate.which_1_own()),c,Candidate.obj_ctx(1n)),
      w1,w2):
  match w1:
    case Structural.ContainsFiber{y1,m1}:
      match w2:
        case Structural.ContainsFiber{y2,m2}:
          +m1_c: Structural.Member<Pair.LinkPair<Candidate.Objects(1n),Candidate.Objects(1n)>,
            Candidate.slot_contains_vcode(1n,Candidate.which_1_own(),c_slot),
            Pair.LinkPair{Candidate.obj_ctx(1n),y1}> =
            %hc : Structural.Member<Pair.LinkPair<Candidate.Objects(1n),Candidate.Objects(1n)>,_,Pair.LinkPair{Candidate.obj_ctx(1n),y1}>
            m1
          +m2_c: Structural.Member<Pair.LinkPair<Candidate.Objects(1n),Candidate.Objects(1n)>,
            Candidate.slot_contains_vcode(1n,Candidate.which_1_own(),c_slot),
            Pair.LinkPair{Candidate.obj_ctx(1n),y2}> =
            %hc : Structural.Member<Pair.LinkPair<Candidate.Objects(1n),Candidate.Objects(1n)>,_,Pair.LinkPair{Candidate.obj_ctx(1n),y2}>
            m2
          spread_contains_subsingleton_1_step(y1,y2,
            slot_contains_extract_idx(1n,Candidate.which_1_own(),c_slot,y1,m1_c),
            slot_contains_extract_idx(1n,Candidate.which_1_own(),c_slot,y2,m2_c))

def spread2_idx_eq_of_same_slot(+c_slot: Index.At(3n), +j1: Index.At(2n), +j2: Index.At(2n),
    heq: {Finite.get(Index.At(3n),2n,Candidate.which_2_spread(),j1) ==
          Finite.get(Index.At(3n),2n,Candidate.which_2_spread(),j2) : Index.At(3n)}) ->
    {j1 == j2 : Index.At(2n)}:
  match j1:
    case Index.ZeroIndex{}:
      match j2:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{Index.ZeroIndex{}}:
          Index.absurd({Index.ZeroIndex{} == Index.NextIndex{Index.ZeroIndex{}} : Index.At(2n)},
            Logic.false_true(Equal.sym(Bool,True{},False{},
              Equal.cong(Index.At(3n),Bool,is_s0,Candidate.s0(),Candidate.s1(),heq))))
        case Index.NextIndex{Index.NextIndex{eb}}:
          Index.absurd({Index.ZeroIndex{} == Index.NextIndex{Index.NextIndex{eb}} : Index.At(2n)},eb)
    case Index.NextIndex{Index.ZeroIndex{}}:
      match j2:
        case Index.ZeroIndex{}:
          Index.absurd({Index.NextIndex{Index.ZeroIndex{}} == Index.ZeroIndex{} : Index.At(2n)},
            Logic.false_true(Equal.cong(Index.At(3n),Bool,is_s0,Candidate.s1(),Candidate.s0(),heq)))
        case Index.NextIndex{Index.ZeroIndex{}}: {==}
        case Index.NextIndex{Index.NextIndex{eb}}:
          Index.absurd({Index.NextIndex{Index.ZeroIndex{}} == Index.NextIndex{Index.NextIndex{eb}} : Index.At(2n)},eb)
    case Index.NextIndex{Index.NextIndex{ea}}:
      Index.absurd({Index.NextIndex{Index.NextIndex{ea}} == j2 : Index.At(2n)},ea)

def spread2_hit_unique(+c_slot: Index.At(3n),
    +h1: Candidate.SlotHit<2n,Candidate.which_2_spread(),c_slot>,
    +h2: Candidate.SlotHit<2n,Candidate.which_2_spread(),c_slot>) ->
    {Candidate.hit_idx(2n,Candidate.which_2_spread(),c_slot,h1) ==
     Candidate.hit_idx(2n,Candidate.which_2_spread(),c_slot,h2) : Index.At(2n)}:
  match h1:
    case Candidate.SlotHit{j1,e1}:
      match h2:
        case Candidate.SlotHit{j2,e2}:
          spread2_idx_eq_of_same_slot(c_slot,j1,j2,
            Equal.trans(Index.At(3n),
              Finite.get(Index.At(3n),2n,Candidate.which_2_spread(),j1),
              c_slot,
              Finite.get(Index.At(3n),2n,Candidate.which_2_spread(),j2),
              e1,Equal.sym(Index.At(3n),Finite.get(Index.At(3n),2n,Candidate.which_2_spread(),j2),c_slot,e2)))

def spread_contains_subsingleton_2_unboxed(+c_slot: Index.At(3n), +y1: Candidate.Objects(2n), +y2: Candidate.Objects(2n),
    +bh1: Vertex.Box<Candidate.SlotHit<2n,Candidate.which_2_spread(),c_slot>>,
    +o1: {Candidate.slot_contains_pair(2n,Candidate.which_2_spread(),c_slot,
            Vertex.unbox(Candidate.SlotHit<2n,Candidate.which_2_spread(),c_slot>,bh1)) ==
          Pair.LinkPair{Candidate.obj_ctx(2n),y1} :
          Pair.LinkPair<Candidate.Objects(2n),Candidate.Objects(2n)>},
    +bh2: Vertex.Box<Candidate.SlotHit<2n,Candidate.which_2_spread(),c_slot>>,
    +o2: {Candidate.slot_contains_pair(2n,Candidate.which_2_spread(),c_slot,
            Vertex.unbox(Candidate.SlotHit<2n,Candidate.which_2_spread(),c_slot>,bh2)) ==
          Pair.LinkPair{Candidate.obj_ctx(2n),y2} :
          Pair.LinkPair<Candidate.Objects(2n),Candidate.Objects(2n)>}) ->
    {y1 == y2 : Candidate.Objects(2n)}:
  +h1: Candidate.SlotHit<2n,Candidate.which_2_spread(),c_slot> =
    Vertex.unbox(Candidate.SlotHit<2n,Candidate.which_2_spread(),c_slot>,bh1)
  +h2: Candidate.SlotHit<2n,Candidate.which_2_spread(),c_slot> =
    Vertex.unbox(Candidate.SlotHit<2n,Candidate.which_2_spread(),c_slot>,bh2)
  +j1: Index.At(2n) = Candidate.hit_idx(2n,Candidate.which_2_spread(),c_slot,h1)
  +j2: Index.At(2n) = Candidate.hit_idx(2n,Candidate.which_2_spread(),c_slot,h2)
  +ey1: {Inr{j1} == y1 : Candidate.Objects(2n)} =
    Equal.cong(Pair.LinkPair<Candidate.Objects(2n),Candidate.Objects(2n)>,Candidate.Objects(2n),
      Pair.right(Candidate.Objects(2n),Candidate.Objects(2n)),
      Pair.LinkPair{Candidate.obj_ctx(2n),Inr{j1}},Pair.LinkPair{Candidate.obj_ctx(2n),y1},o1)
  +ey2: {Inr{j2} == y2 : Candidate.Objects(2n)} =
    Equal.cong(Pair.LinkPair<Candidate.Objects(2n),Candidate.Objects(2n)>,Candidate.Objects(2n),
      Pair.right(Candidate.Objects(2n),Candidate.Objects(2n)),
      Pair.LinkPair{Candidate.obj_ctx(2n),Inr{j2}},Pair.LinkPair{Candidate.obj_ctx(2n),y2},o2)
  Equal.trans(Candidate.Objects(2n),y1,Inr{j1},y2,
    Equal.sym(Candidate.Objects(2n),Inr{j1},y1,ey1),
    Equal.trans(Candidate.Objects(2n),Inr{j1},Inr{j2},y2,
      Equal.cong(Index.At(2n),Candidate.Objects(2n),Candidate.obj_child(2n),j1,j2,
        spread2_hit_unique(c_slot,h1,h2)),
      ey2))

def spread_contains_subsingleton_2_cast(+c_slot: Index.At(3n), +y1: Candidate.Objects(2n), +y2: Candidate.Objects(2n),
    m1_c: Structural.Member<Pair.LinkPair<Candidate.Objects(2n),Candidate.Objects(2n)>,
      Candidate.slot_contains_vcode(2n,Candidate.which_2_spread(),c_slot),
      Pair.LinkPair{Candidate.obj_ctx(2n),y1}>,
    m2_c: Structural.Member<Pair.LinkPair<Candidate.Objects(2n),Candidate.Objects(2n)>,
      Candidate.slot_contains_vcode(2n,Candidate.which_2_spread(),c_slot),
      Pair.LinkPair{Candidate.obj_ctx(2n),y2}>) ->
    {y1 == y2 : Candidate.Objects(2n)}:
  with_member_poly(Pair.LinkPair<Candidate.Objects(2n),Candidate.Objects(2n)>,
    Candidate.slot_contains_vcode(2n,Candidate.which_2_spread(),c_slot),
    Pair.LinkPair{Candidate.obj_ctx(2n),y1},
    {y1 == y2 : Candidate.Objects(2n)},
    m1_c,
    bh1 => o1 =>
      with_member_poly(Pair.LinkPair<Candidate.Objects(2n),Candidate.Objects(2n)>,
        Candidate.slot_contains_vcode(2n,Candidate.which_2_spread(),c_slot),
        Pair.LinkPair{Candidate.obj_ctx(2n),y2},
        {y1 == y2 : Candidate.Objects(2n)},
        m2_c,
        bh2 => o2 =>
          spread_contains_subsingleton_2_unboxed(c_slot,y1,y2,bh1,o1,bh2,o2)))

def spread_contains_subsingleton_2(+c_slot: Index.At(3n), +c: Index.At(7n),
    +hc: {Structural.contains_at(7n,Candidate.Objects(2n),Candidate.config(2n,Candidate.which_2_spread()),c) ==
          Candidate.slot_contains_vcode(2n,Candidate.which_2_spread(),c_slot) :
          Vertex.Code<Pair.LinkPair<Candidate.Objects(2n),Candidate.Objects(2n)>>},
    +w1: Structural.ContainsFiber<7n,Candidate.Objects(2n),Candidate.config(2n,Candidate.which_2_spread()),c,Candidate.obj_ctx(2n)>,
    +w2: Structural.ContainsFiber<7n,Candidate.Objects(2n),Candidate.config(2n,Candidate.which_2_spread()),c,Candidate.obj_ctx(2n)>) ->
    Key.Same(
      Structural.ContainsFiber<7n,Candidate.Objects(2n),Candidate.config(2n,Candidate.which_2_spread()),c,Candidate.obj_ctx(2n)>,
      Candidate.Objects(2n),
      Structural.contains_fiber_key(7n,Candidate.Objects(2n),Candidate.config(2n,Candidate.which_2_spread()),c,Candidate.obj_ctx(2n)),
      w1,w2):
  match w1:
    case Structural.ContainsFiber{y1,m1}:
      match w2:
        case Structural.ContainsFiber{y2,m2}:
          +m1_c: Structural.Member<Pair.LinkPair<Candidate.Objects(2n),Candidate.Objects(2n)>,
            Candidate.slot_contains_vcode(2n,Candidate.which_2_spread(),c_slot),
            Pair.LinkPair{Candidate.obj_ctx(2n),y1}> =
            %hc : Structural.Member<Pair.LinkPair<Candidate.Objects(2n),Candidate.Objects(2n)>,_,Pair.LinkPair{Candidate.obj_ctx(2n),y1}>
            m1
          +m2_c: Structural.Member<Pair.LinkPair<Candidate.Objects(2n),Candidate.Objects(2n)>,
            Candidate.slot_contains_vcode(2n,Candidate.which_2_spread(),c_slot),
            Pair.LinkPair{Candidate.obj_ctx(2n),y2}> =
            %hc : Structural.Member<Pair.LinkPair<Candidate.Objects(2n),Candidate.Objects(2n)>,_,Pair.LinkPair{Candidate.obj_ctx(2n),y2}>
            m2
          spread_contains_subsingleton_2_cast(c_slot,y1,y2,m1_c,m2_c)

def AllChildrenOptional(+k: Nat, +s: Structural.Configuration<7n,Candidate.Objects(k)>) -> Type:
  Range.InRange(Structural.ContainsFiber<7n,Candidate.Objects(k),s,Source.d2(),Candidate.obj_ctx(k)>,
    Candidate.Objects(k),Structural.contains_fiber_key(7n,Candidate.Objects(k),s,Source.d2(),Candidate.obj_ctx(k)),Defaults.optional()) &
  (Range.InRange(Structural.ContainsFiber<7n,Candidate.Objects(k),s,Source.d3(),Candidate.obj_ctx(k)>,
     Candidate.Objects(k),Structural.contains_fiber_key(7n,Candidate.Objects(k),s,Source.d3(),Candidate.obj_ctx(k)),Defaults.optional()) &
   Range.InRange(Structural.ContainsFiber<7n,Candidate.Objects(k),s,Source.d6(),Candidate.obj_ctx(k)>,
     Candidate.Objects(k),Structural.contains_fiber_key(7n,Candidate.Objects(k),s,Source.d6(),Candidate.obj_ctx(k)),Defaults.optional()))

def xor_0_all_optional() -> AllChildrenOptional(0n,Candidate.config(0n,Candidate.which_0())):
  (optional_of_subsingleton(
     Structural.ContainsFiber<7n,Candidate.Objects(0n),Candidate.config(0n,Candidate.which_0()),Source.d2(),Candidate.obj_ctx(0n)>,
     Candidate.Objects(0n),
     Structural.contains_fiber_key(7n,Candidate.Objects(0n),Candidate.config(0n,Candidate.which_0()),Source.d2(),Candidate.obj_ctx(0n)),
     w1 => w2 => spread_contains_subsingleton_0(Candidate.s0(),Source.d2(),{==},w1,w2)),
   (optional_of_subsingleton(
      Structural.ContainsFiber<7n,Candidate.Objects(0n),Candidate.config(0n,Candidate.which_0()),Source.d3(),Candidate.obj_ctx(0n)>,
      Candidate.Objects(0n),
      Structural.contains_fiber_key(7n,Candidate.Objects(0n),Candidate.config(0n,Candidate.which_0()),Source.d3(),Candidate.obj_ctx(0n)),
      w1 => w2 => spread_contains_subsingleton_0(Candidate.s1(),Source.d3(),{==},w1,w2)),
    optional_of_subsingleton(
      Structural.ContainsFiber<7n,Candidate.Objects(0n),Candidate.config(0n,Candidate.which_0()),Source.d6(),Candidate.obj_ctx(0n)>,
      Candidate.Objects(0n),
      Structural.contains_fiber_key(7n,Candidate.Objects(0n),Candidate.config(0n,Candidate.which_0()),Source.d6(),Candidate.obj_ctx(0n)),
      w1 => w2 => spread_contains_subsingleton_0(Candidate.s2(),Source.d6(),{==},w1,w2))))

def xor_1_all_optional() -> AllChildrenOptional(1n,Candidate.config(1n,Candidate.which_1_own())):
  (optional_of_subsingleton(
     Structural.ContainsFiber<7n,Candidate.Objects(1n),Candidate.config(1n,Candidate.which_1_own()),Source.d2(),Candidate.obj_ctx(1n)>,
     Candidate.Objects(1n),
     Structural.contains_fiber_key(7n,Candidate.Objects(1n),Candidate.config(1n,Candidate.which_1_own()),Source.d2(),Candidate.obj_ctx(1n)),
     w1 => w2 => spread_contains_subsingleton_1(Candidate.s0(),Source.d2(),{==},w1,w2)),
   (optional_of_subsingleton(
      Structural.ContainsFiber<7n,Candidate.Objects(1n),Candidate.config(1n,Candidate.which_1_own()),Source.d3(),Candidate.obj_ctx(1n)>,
      Candidate.Objects(1n),
      Structural.contains_fiber_key(7n,Candidate.Objects(1n),Candidate.config(1n,Candidate.which_1_own()),Source.d3(),Candidate.obj_ctx(1n)),
      w1 => w2 => spread_contains_subsingleton_1(Candidate.s1(),Source.d3(),{==},w1,w2)),
    optional_of_subsingleton(
      Structural.ContainsFiber<7n,Candidate.Objects(1n),Candidate.config(1n,Candidate.which_1_own()),Source.d6(),Candidate.obj_ctx(1n)>,
      Candidate.Objects(1n),
      Structural.contains_fiber_key(7n,Candidate.Objects(1n),Candidate.config(1n,Candidate.which_1_own()),Source.d6(),Candidate.obj_ctx(1n)),
      w1 => w2 => spread_contains_subsingleton_1(Candidate.s2(),Source.d6(),{==},w1,w2))))

def xor_2_all_optional() -> AllChildrenOptional(2n,Candidate.config(2n,Candidate.which_2_spread())):
  (optional_of_subsingleton(
     Structural.ContainsFiber<7n,Candidate.Objects(2n),Candidate.config(2n,Candidate.which_2_spread()),Source.d2(),Candidate.obj_ctx(2n)>,
     Candidate.Objects(2n),
     Structural.contains_fiber_key(7n,Candidate.Objects(2n),Candidate.config(2n,Candidate.which_2_spread()),Source.d2(),Candidate.obj_ctx(2n)),
     w1 => w2 => spread_contains_subsingleton_2(Candidate.s0(),Source.d2(),{==},w1,w2)),
   (optional_of_subsingleton(
      Structural.ContainsFiber<7n,Candidate.Objects(2n),Candidate.config(2n,Candidate.which_2_spread()),Source.d3(),Candidate.obj_ctx(2n)>,
      Candidate.Objects(2n),
      Structural.contains_fiber_key(7n,Candidate.Objects(2n),Candidate.config(2n,Candidate.which_2_spread()),Source.d3(),Candidate.obj_ctx(2n)),
      w1 => w2 => spread_contains_subsingleton_2(Candidate.s1(),Source.d3(),{==},w1,w2)),
    optional_of_subsingleton(
      Structural.ContainsFiber<7n,Candidate.Objects(2n),Candidate.config(2n,Candidate.which_2_spread()),Source.d6(),Candidate.obj_ctx(2n)>,
      Candidate.Objects(2n),
      Structural.contains_fiber_key(7n,Candidate.Objects(2n),Candidate.config(2n,Candidate.which_2_spread()),Source.d6(),Candidate.obj_ctx(2n)),
      w1 => w2 => spread_contains_subsingleton_2(Candidate.s2(),Source.d6(),{==},w1,w2))))

# ============================================================================
# Section 5: Overlapping Own + Inherited Visibility & Single-Site Mutation
# ============================================================================

def overlap_two_head_paths_one_object() ->
    Structural.InContains(7n,Candidate.Objects(2n),Candidate.overlap_config(True{}),
      Source.d2(),Candidate.obj_ctx(2n),Inr{Candidate.i2_0()}) &
    Structural.InContains(7n,Candidate.Objects(2n),Candidate.overlap_config(True{}),
      Source.d6(),Candidate.obj_ctx(2n),Inr{Candidate.i2_0()}):
  (singleton_member(Pair.LinkPair<Candidate.Objects(2n),Candidate.Objects(2n)>,
     Pair.LinkPair{Candidate.obj_ctx(2n),Inr{Candidate.i2_0()}}),
   singleton_member(Pair.LinkPair<Candidate.Objects(2n),Candidate.Objects(2n)>,
     Pair.LinkPair{Candidate.obj_ctx(2n),Inr{Candidate.i2_0()}}))

def singleton_contains_to_heads(+share: Bool, +c: Index.At(7n), +p_decl: Index.At(7n),
    +p0_obj: Candidate.Objects(2n), +x0_obj: Candidate.Objects(2n),
    +hpar_eq: {Core.row_parent(7n,Source.core_for(None{}),c) == Some{p_decl} : Maybe<&2,Index.At(7n)>},
    +hc_cont: {Structural.contains_at(7n,Candidate.Objects(2n),Candidate.overlap_config(share),c) ==
               Candidate.singleton_vcode(Pair.LinkPair<Candidate.Objects(2n),Candidate.Objects(2n)>,
                 Pair.LinkPair{p0_obj,x0_obj}) :
               Vertex.Code<Pair.LinkPair<Candidate.Objects(2n),Candidate.Objects(2n)>>},
    +hc_head: {Structural.head_at(7n,Candidate.Objects(2n),Candidate.overlap_config(share),c) ==
               Candidate.singleton_vcode(Candidate.Objects(2n),x0_obj) : Vertex.Code<Candidate.Objects(2n)>},
    +hp_head: {Structural.head_at(7n,Candidate.Objects(2n),Candidate.overlap_config(share),p_decl) ==
               Candidate.singleton_vcode(Candidate.Objects(2n),p0_obj) : Vertex.Code<Candidate.Objects(2n)>},
    +p: Candidate.Objects(2n), +x: Candidate.Objects(2n),
    hcont: Structural.InContains(7n,Candidate.Objects(2n),Candidate.overlap_config(share),c,p,x)) ->
    Structural.InHead(7n,Candidate.Objects(2n),Candidate.overlap_config(share),c,x) &
    (&p0: Index.At(7n) ->
      ({Core.row_parent(7n,Source.core_for(None{}),c) == Some{p0} : Maybe<&2,Index.At(7n)>} &
       Structural.InHead(7n,Candidate.Objects(2n),Candidate.overlap_config(share),p0,p))):
  +m_c: Structural.Member<Pair.LinkPair<Candidate.Objects(2n),Candidate.Objects(2n)>,
    Candidate.singleton_vcode(Pair.LinkPair<Candidate.Objects(2n),Candidate.Objects(2n)>,Pair.LinkPair{p0_obj,x0_obj}),
    Pair.LinkPair{p,x}> =
    %hc_cont : Structural.Member<Pair.LinkPair<Candidate.Objects(2n),Candidate.Objects(2n)>,_,Pair.LinkPair{p,x}>
    hcont
  +eq: {Pair.LinkPair{p0_obj,x0_obj} == Pair.LinkPair{p,x} : Pair.LinkPair<Candidate.Objects(2n),Candidate.Objects(2n)>} =
    singleton_member_eq(Pair.LinkPair<Candidate.Objects(2n),Candidate.Objects(2n)>,
      Pair.LinkPair{p0_obj,x0_obj},Pair.LinkPair{p,x},m_c)
  +ep: {p0_obj == p : Candidate.Objects(2n)} =
    Equal.cong(Pair.LinkPair<Candidate.Objects(2n),Candidate.Objects(2n)>,Candidate.Objects(2n),
      Pair.left(Candidate.Objects(2n),Candidate.Objects(2n)),Pair.LinkPair{p0_obj,x0_obj},Pair.LinkPair{p,x},eq)
  +ex: {x0_obj == x : Candidate.Objects(2n)} =
    Equal.cong(Pair.LinkPair<Candidate.Objects(2n),Candidate.Objects(2n)>,Candidate.Objects(2n),
      Pair.right(Candidate.Objects(2n),Candidate.Objects(2n)),Pair.LinkPair{p0_obj,x0_obj},Pair.LinkPair{p,x},eq)
  +hp0: Structural.Member<Candidate.Objects(2n),Candidate.singleton_vcode(Candidate.Objects(2n),p0_obj),p> =
    %ep : Structural.Member<Candidate.Objects(2n),Candidate.singleton_vcode(Candidate.Objects(2n),p0_obj),_>
    singleton_member(Candidate.Objects(2n),p0_obj)
  +hx0: Structural.Member<Candidate.Objects(2n),Candidate.singleton_vcode(Candidate.Objects(2n),x0_obj),x> =
    %ex : Structural.Member<Candidate.Objects(2n),Candidate.singleton_vcode(Candidate.Objects(2n),x0_obj),_>
    singleton_member(Candidate.Objects(2n),x0_obj)
  +hp_m: Structural.InHead(7n,Candidate.Objects(2n),Candidate.overlap_config(share),p_decl,p) =
    %h@Equal.sym(Vertex.Code<Candidate.Objects(2n)>,
      Structural.head_at(7n,Candidate.Objects(2n),Candidate.overlap_config(share),p_decl),
      Candidate.singleton_vcode(Candidate.Objects(2n),p0_obj),hp_head) :
      Structural.Member<Candidate.Objects(2n),_,p>
    hp0
  +hx_m: Structural.InHead(7n,Candidate.Objects(2n),Candidate.overlap_config(share),c,x) =
    %h@Equal.sym(Vertex.Code<Candidate.Objects(2n)>,
      Structural.head_at(7n,Candidate.Objects(2n),Candidate.overlap_config(share),c),
      Candidate.singleton_vcode(Candidate.Objects(2n),x0_obj),hc_head) :
      Structural.Member<Candidate.Objects(2n),_,x>
    hx0
  (hx_m,(p_decl,(hpar_eq,hp_m)))

def overlap_contains_typed_at(+share: Bool, +d: Index.At(7n),
    +p: Candidate.Objects(2n), +x: Candidate.Objects(2n),
    hcont: Structural.InContains(7n,Candidate.Objects(2n),Candidate.overlap_config(share),d,p,x)) ->
    Structural.InHead(7n,Candidate.Objects(2n),Candidate.overlap_config(share),d,x) &
    (&p0: Index.At(7n) ->
      ({Core.row_parent(7n,Source.core_for(None{}),d) == Some{p0} : Maybe<&2,Index.At(7n)>} &
       Structural.InHead(7n,Candidate.Objects(2n),Candidate.overlap_config(share),p0,p))):
  match d:
    case Index.ZeroIndex{}:
      empty_member_absurd(Pair.LinkPair<Candidate.Objects(2n),Candidate.Objects(2n)>,
        Structural.InHead(7n,Candidate.Objects(2n),Candidate.overlap_config(share),Source.d0(),x) &
        (&p0: Index.At(7n) -> ({Core.row_parent(7n,Source.core_for(None{}),Source.d0()) == Some{p0} : Maybe<&2,Index.At(7n)>} &
          Structural.InHead(7n,Candidate.Objects(2n),Candidate.overlap_config(share),p0,p))),
        Pair.LinkPair{p,x},hcont)
    case Index.NextIndex{Index.ZeroIndex{}}:
      singleton_contains_to_heads(share,Source.d1(),Source.d0(),Candidate.obj_root(2n),Candidate.obj_ctx(2n),{==},{==},{==},{==},p,x,hcont)
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      singleton_contains_to_heads(share,Source.d2(),Source.d1(),Candidate.obj_ctx(2n),Inr{Candidate.i2_0()},{==},{==},{==},{==},p,x,hcont)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      empty_member_absurd(Pair.LinkPair<Candidate.Objects(2n),Candidate.Objects(2n)>,
        Structural.InHead(7n,Candidate.Objects(2n),Candidate.overlap_config(share),Source.d3(),x) &
        (&p0: Index.At(7n) -> ({Core.row_parent(7n,Source.core_for(None{}),Source.d3()) == Some{p0} : Maybe<&2,Index.At(7n)>} &
          Structural.InHead(7n,Candidate.Objects(2n),Candidate.overlap_config(share),p0,p))),
        Pair.LinkPair{p,x},hcont)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}:
      singleton_contains_to_heads(share,Source.d4(),Source.d0(),Candidate.obj_root(2n),Candidate.obj_target(2n),{==},{==},{==},{==},p,x,hcont)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}:
      empty_member_absurd(Pair.LinkPair<Candidate.Objects(2n),Candidate.Objects(2n)>,
        Structural.InHead(7n,Candidate.Objects(2n),Candidate.overlap_config(share),Source.d5(),x) &
        (&p0: Index.At(7n) -> ({Core.row_parent(7n,Source.core_for(None{}),Source.d5()) == Some{p0} : Maybe<&2,Index.At(7n)>} &
          Structural.InHead(7n,Candidate.Objects(2n),Candidate.overlap_config(share),p0,p))),
        Pair.LinkPair{p,x},hcont)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}:
      singleton_contains_to_heads(share,Source.d6(),Source.d5(),Candidate.obj_ctx(2n),Candidate.overlap_inh_obj(share),{==},{==},{==},{==},p,x,hcont)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}}}:
      Index.absurd(
        Structural.InHead(7n,Candidate.Objects(2n),Candidate.overlap_config(share),
          Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}}},x) &
        (&p0: Index.At(7n) -> ({Core.row_parent(7n,Source.core_for(None{}),
          Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}}}) == Some{p0} : Maybe<&2,Index.At(7n)>} &
          Structural.InHead(7n,Candidate.Objects(2n),Candidate.overlap_config(share),p0,p))),
        emp)

def overlap_deref_typed_at(+share: Bool, +d: Index.At(7n),
    +x: Candidate.Objects(2n), +t: Candidate.Objects(2n),
    hderef: Structural.InDeref(7n,Candidate.Objects(2n),Candidate.overlap_config(share),d,x,t)) ->
    Structural.InHead(7n,Candidate.Objects(2n),Candidate.overlap_config(share),d,x) &
    (&t0: Index.At(7n) ->
      ({Core.row_target(7n,Source.core_for(None{}),d) == Some{t0} : Maybe<&2,Index.At(7n)>} &
       Structural.InHead(7n,Candidate.Objects(2n),Candidate.overlap_config(share),t0,t))):
  match d:
    case Index.ZeroIndex{}:
      empty_member_absurd(Pair.LinkPair<Candidate.Objects(2n),Candidate.Objects(2n)>,
        Structural.InHead(7n,Candidate.Objects(2n),Candidate.overlap_config(share),Source.d0(),x) &
        (&t0: Index.At(7n) -> ({Core.row_target(7n,Source.core_for(None{}),Source.d0()) == Some{t0} : Maybe<&2,Index.At(7n)>} &
          Structural.InHead(7n,Candidate.Objects(2n),Candidate.overlap_config(share),t0,t))),
        Pair.LinkPair{x,t},hderef)
    case Index.NextIndex{Index.ZeroIndex{}}:
      empty_member_absurd(Pair.LinkPair<Candidate.Objects(2n),Candidate.Objects(2n)>,
        Structural.InHead(7n,Candidate.Objects(2n),Candidate.overlap_config(share),Source.d1(),x) &
        (&t0: Index.At(7n) -> ({Core.row_target(7n,Source.core_for(None{}),Source.d1()) == Some{t0} : Maybe<&2,Index.At(7n)>} &
          Structural.InHead(7n,Candidate.Objects(2n),Candidate.overlap_config(share),t0,t))),
        Pair.LinkPair{x,t},hderef)
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      +eq: {Pair.LinkPair{Inr{Candidate.i2_0()},Candidate.obj_target(2n)} == Pair.LinkPair{x,t} :
            Pair.LinkPair<Candidate.Objects(2n),Candidate.Objects(2n)>} =
        singleton_member_eq(Pair.LinkPair<Candidate.Objects(2n),Candidate.Objects(2n)>,
          Pair.LinkPair{Inr{Candidate.i2_0()},Candidate.obj_target(2n)},Pair.LinkPair{x,t},hderef)
      +ex: {Inr{Candidate.i2_0()} == x : Candidate.Objects(2n)} =
        Equal.cong(Pair.LinkPair<Candidate.Objects(2n),Candidate.Objects(2n)>,Candidate.Objects(2n),
          Pair.left(Candidate.Objects(2n),Candidate.Objects(2n)),
          Pair.LinkPair{Inr{Candidate.i2_0()},Candidate.obj_target(2n)},Pair.LinkPair{x,t},eq)
      +et: {Candidate.obj_target(2n) == t : Candidate.Objects(2n)} =
        Equal.cong(Pair.LinkPair<Candidate.Objects(2n),Candidate.Objects(2n)>,Candidate.Objects(2n),
          Pair.right(Candidate.Objects(2n),Candidate.Objects(2n)),
          Pair.LinkPair{Inr{Candidate.i2_0()},Candidate.obj_target(2n)},Pair.LinkPair{x,t},eq)
      +hx: Structural.InHead(7n,Candidate.Objects(2n),Candidate.overlap_config(share),Source.d2(),x) =
        %ex : Structural.InHead(7n,Candidate.Objects(2n),Candidate.overlap_config(share),Source.d2(),_)
        singleton_member(Candidate.Objects(2n),Inr{Candidate.i2_0()})
      +ht: Structural.InHead(7n,Candidate.Objects(2n),Candidate.overlap_config(share),Source.d4(),t) =
        %et : Structural.InHead(7n,Candidate.Objects(2n),Candidate.overlap_config(share),Source.d4(),_)
        singleton_member(Candidate.Objects(2n),Candidate.obj_target(2n))
      (hx,(Source.d4(),({==},ht)))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      empty_member_absurd(Pair.LinkPair<Candidate.Objects(2n),Candidate.Objects(2n)>,
        Structural.InHead(7n,Candidate.Objects(2n),Candidate.overlap_config(share),Source.d3(),x) &
        (&t0: Index.At(7n) -> ({Core.row_target(7n,Source.core_for(None{}),Source.d3()) == Some{t0} : Maybe<&2,Index.At(7n)>} &
          Structural.InHead(7n,Candidate.Objects(2n),Candidate.overlap_config(share),t0,t))),
        Pair.LinkPair{x,t},hderef)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}:
      empty_member_absurd(Pair.LinkPair<Candidate.Objects(2n),Candidate.Objects(2n)>,
        Structural.InHead(7n,Candidate.Objects(2n),Candidate.overlap_config(share),Source.d4(),x) &
        (&t0: Index.At(7n) -> ({Core.row_target(7n,Source.core_for(None{}),Source.d4()) == Some{t0} : Maybe<&2,Index.At(7n)>} &
          Structural.InHead(7n,Candidate.Objects(2n),Candidate.overlap_config(share),t0,t))),
        Pair.LinkPair{x,t},hderef)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}:
      empty_member_absurd(Pair.LinkPair<Candidate.Objects(2n),Candidate.Objects(2n)>,
        Structural.InHead(7n,Candidate.Objects(2n),Candidate.overlap_config(share),Source.d5(),x) &
        (&t0: Index.At(7n) -> ({Core.row_target(7n,Source.core_for(None{}),Source.d5()) == Some{t0} : Maybe<&2,Index.At(7n)>} &
          Structural.InHead(7n,Candidate.Objects(2n),Candidate.overlap_config(share),t0,t))),
        Pair.LinkPair{x,t},hderef)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}:
      +inh_obj: Candidate.Objects(2n) = Candidate.overlap_inh_obj(share)
      +eq: {Pair.LinkPair{inh_obj,Candidate.obj_target(2n)} == Pair.LinkPair{x,t} :
            Pair.LinkPair<Candidate.Objects(2n),Candidate.Objects(2n)>} =
        singleton_member_eq(Pair.LinkPair<Candidate.Objects(2n),Candidate.Objects(2n)>,
          Pair.LinkPair{inh_obj,Candidate.obj_target(2n)},Pair.LinkPair{x,t},hderef)
      +ex: {inh_obj == x : Candidate.Objects(2n)} =
        Equal.cong(Pair.LinkPair<Candidate.Objects(2n),Candidate.Objects(2n)>,Candidate.Objects(2n),
          Pair.left(Candidate.Objects(2n),Candidate.Objects(2n)),
          Pair.LinkPair{inh_obj,Candidate.obj_target(2n)},Pair.LinkPair{x,t},eq)
      +et: {Candidate.obj_target(2n) == t : Candidate.Objects(2n)} =
        Equal.cong(Pair.LinkPair<Candidate.Objects(2n),Candidate.Objects(2n)>,Candidate.Objects(2n),
          Pair.right(Candidate.Objects(2n),Candidate.Objects(2n)),
          Pair.LinkPair{inh_obj,Candidate.obj_target(2n)},Pair.LinkPair{x,t},eq)
      +hx: Structural.InHead(7n,Candidate.Objects(2n),Candidate.overlap_config(share),Source.d6(),x) =
        %ex : Structural.InHead(7n,Candidate.Objects(2n),Candidate.overlap_config(share),Source.d6(),_)
        singleton_member(Candidate.Objects(2n),inh_obj)
      +ht: Structural.InHead(7n,Candidate.Objects(2n),Candidate.overlap_config(share),Source.d4(),t) =
        %et : Structural.InHead(7n,Candidate.Objects(2n),Candidate.overlap_config(share),Source.d4(),_)
        singleton_member(Candidate.Objects(2n),Candidate.obj_target(2n))
      (hx,(Source.d4(),({==},ht)))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}}}:
      Index.absurd(
        Structural.InHead(7n,Candidate.Objects(2n),Candidate.overlap_config(share),
          Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}}},x) &
        (&t0: Index.At(7n) -> ({Core.row_target(7n,Source.core_for(None{}),
          Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}}}) == Some{t0} : Maybe<&2,Index.At(7n)>} &
          Structural.InHead(7n,Candidate.Objects(2n),Candidate.overlap_config(share),t0,t))),
        emp)

def overlap_typed(+share: Bool) ->
    Structural.Typed(7n,Candidate.Objects(2n),Source.core_for(None{}),Candidate.overlap_config(share)):
  (d => p => x => hcont => overlap_contains_typed_at(share,d,p,x,hcont),
   d => x => t => hderef => overlap_deref_typed_at(share,d,x,t,hderef))

def overlap_typed_copies(+share: Bool, +len: Nat) ->
    Structural.Copies(len,Structural.Typed(7n,Candidate.Objects(2n),Source.core_for(None{}),Candidate.overlap_config(share))):
  match len:
    case 0n: Unit{}
    case 1n+q: (overlap_typed(share),overlap_typed_copies(share,q))

def overlap_ast_bct(+share: Bool) ->
    Semantics.BatchChildTyped(7n,Candidate.Objects(2n),CompileFamily.family_code(Source.ast_xor(),Source.d0()),
      Candidate.overlap_config(share),Source.d1()):
  x => len => ws =>
    build_bct_vec(7n,Candidate.Objects(2n),Source.core_for(None{}),
      CompileFamily.family_code(Source.ast_xor(),Source.d0()),
      Candidate.overlap_config(share),Source.d1(),x,
      q => overlap_typed_copies(share,q),
      q => ast_pcast_copies(Source.ast_xor(),Source.d0(),q),
      len,ws)

# For BOTH share = True{} AND share = False{}, every individual child fiber (d2, d3, d6) is optional (0..1)!
def singleton_contains_fiber_subsingleton(+share: Bool, +c: Index.At(7n), +y0: Candidate.Objects(2n),
    +hc: {Structural.contains_at(7n,Candidate.Objects(2n),Candidate.overlap_config(share),c) ==
          Candidate.singleton_vcode(Pair.LinkPair<Candidate.Objects(2n),Candidate.Objects(2n)>,
            Pair.LinkPair{Candidate.obj_ctx(2n),y0}) :
          Vertex.Code<Pair.LinkPair<Candidate.Objects(2n),Candidate.Objects(2n)>>},
    +w1: Structural.ContainsFiber<7n,Candidate.Objects(2n),Candidate.overlap_config(share),c,Candidate.obj_ctx(2n)>,
    +w2: Structural.ContainsFiber<7n,Candidate.Objects(2n),Candidate.overlap_config(share),c,Candidate.obj_ctx(2n)>) ->
    Key.Same(
      Structural.ContainsFiber<7n,Candidate.Objects(2n),Candidate.overlap_config(share),c,Candidate.obj_ctx(2n)>,
      Candidate.Objects(2n),
      Structural.contains_fiber_key(7n,Candidate.Objects(2n),Candidate.overlap_config(share),c,Candidate.obj_ctx(2n)),
      w1,w2):
  match w1:
    case Structural.ContainsFiber{y1,m1}:
      match w2:
        case Structural.ContainsFiber{y2,m2}:
          +m1_c: Structural.Member<Pair.LinkPair<Candidate.Objects(2n),Candidate.Objects(2n)>,
            Candidate.singleton_vcode(Pair.LinkPair<Candidate.Objects(2n),Candidate.Objects(2n)>,Pair.LinkPair{Candidate.obj_ctx(2n),y0}),
            Pair.LinkPair{Candidate.obj_ctx(2n),y1}> =
            %hc : Structural.Member<Pair.LinkPair<Candidate.Objects(2n),Candidate.Objects(2n)>,_,Pair.LinkPair{Candidate.obj_ctx(2n),y1}>
            m1
          +m2_c: Structural.Member<Pair.LinkPair<Candidate.Objects(2n),Candidate.Objects(2n)>,
            Candidate.singleton_vcode(Pair.LinkPair<Candidate.Objects(2n),Candidate.Objects(2n)>,Pair.LinkPair{Candidate.obj_ctx(2n),y0}),
            Pair.LinkPair{Candidate.obj_ctx(2n),y2}> =
            %hc : Structural.Member<Pair.LinkPair<Candidate.Objects(2n),Candidate.Objects(2n)>,_,Pair.LinkPair{Candidate.obj_ctx(2n),y2}>
            m2
          +ey1: {y0 == y1 : Candidate.Objects(2n)} =
            Equal.cong(Pair.LinkPair<Candidate.Objects(2n),Candidate.Objects(2n)>,Candidate.Objects(2n),
              Pair.right(Candidate.Objects(2n),Candidate.Objects(2n)),
              Pair.LinkPair{Candidate.obj_ctx(2n),y0},Pair.LinkPair{Candidate.obj_ctx(2n),y1},
              singleton_member_eq(Pair.LinkPair<Candidate.Objects(2n),Candidate.Objects(2n)>,
                Pair.LinkPair{Candidate.obj_ctx(2n),y0},Pair.LinkPair{Candidate.obj_ctx(2n),y1},m1_c))
          +ey2: {y0 == y2 : Candidate.Objects(2n)} =
            Equal.cong(Pair.LinkPair<Candidate.Objects(2n),Candidate.Objects(2n)>,Candidate.Objects(2n),
              Pair.right(Candidate.Objects(2n),Candidate.Objects(2n)),
              Pair.LinkPair{Candidate.obj_ctx(2n),y0},Pair.LinkPair{Candidate.obj_ctx(2n),y2},
              singleton_member_eq(Pair.LinkPair<Candidate.Objects(2n),Candidate.Objects(2n)>,
                Pair.LinkPair{Candidate.obj_ctx(2n),y0},Pair.LinkPair{Candidate.obj_ctx(2n),y2},m2_c))
          Equal.trans(Candidate.Objects(2n),y1,y0,y2,Equal.sym(Candidate.Objects(2n),y0,y1,ey1),ey2)

def overlap_d3_contains_subsingleton(+share: Bool,
    w1: Structural.ContainsFiber<7n,Candidate.Objects(2n),Candidate.overlap_config(share),Source.d3(),Candidate.obj_ctx(2n)>,
    -w2: Structural.ContainsFiber<7n,Candidate.Objects(2n),Candidate.overlap_config(share),Source.d3(),Candidate.obj_ctx(2n)>) ->
    Key.Same(
      Structural.ContainsFiber<7n,Candidate.Objects(2n),Candidate.overlap_config(share),Source.d3(),Candidate.obj_ctx(2n)>,
      Candidate.Objects(2n),
      Structural.contains_fiber_key(7n,Candidate.Objects(2n),Candidate.overlap_config(share),Source.d3(),Candidate.obj_ctx(2n)),
      w1,w2):
  match w1:
    case Structural.ContainsFiber{y1,m1}:
      empty_member_absurd(Pair.LinkPair<Candidate.Objects(2n),Candidate.Objects(2n)>,
        Key.Same(
          Structural.ContainsFiber<7n,Candidate.Objects(2n),Candidate.overlap_config(share),Source.d3(),Candidate.obj_ctx(2n)>,
          Candidate.Objects(2n),
          Structural.contains_fiber_key(7n,Candidate.Objects(2n),Candidate.overlap_config(share),Source.d3(),Candidate.obj_ctx(2n)),
          Structural.ContainsFiber{y1,m1},w2),
        Pair.LinkPair{Candidate.obj_ctx(2n),y1},m1)

def overlap_optional_fibers_hold(+share: Bool) -> AllChildrenOptional(2n,Candidate.overlap_config(share)):
  (optional_of_subsingleton(
     Structural.ContainsFiber<7n,Candidate.Objects(2n),Candidate.overlap_config(share),Source.d2(),Candidate.obj_ctx(2n)>,
     Candidate.Objects(2n),
     Structural.contains_fiber_key(7n,Candidate.Objects(2n),Candidate.overlap_config(share),Source.d2(),Candidate.obj_ctx(2n)),
     w1 => w2 => singleton_contains_fiber_subsingleton(share,Source.d2(),Inr{Candidate.i2_0()},{==},w1,w2)),
   (optional_of_subsingleton(
      Structural.ContainsFiber<7n,Candidate.Objects(2n),Candidate.overlap_config(share),Source.d3(),Candidate.obj_ctx(2n)>,
      Candidate.Objects(2n),
      Structural.contains_fiber_key(7n,Candidate.Objects(2n),Candidate.overlap_config(share),Source.d3(),Candidate.obj_ctx(2n)),
      w1 => w2 => overlap_d3_contains_subsingleton(share,w1,w2)),
    optional_of_subsingleton(
      Structural.ContainsFiber<7n,Candidate.Objects(2n),Candidate.overlap_config(share),Source.d6(),Candidate.obj_ctx(2n)>,
      Candidate.Objects(2n),
      Structural.contains_fiber_key(7n,Candidate.Objects(2n),Candidate.overlap_config(share),Source.d6(),Candidate.obj_ctx(2n)),
      w1 => w2 => singleton_contains_fiber_subsingleton(share,Source.d6(),Candidate.overlap_inh_obj(share),{==},w1,w2))))

# share = True{}: all child objects at obj_ctx(2n) equal Inr{i2_0()}, so union cardinality is 1!
def overlap_true_child_eq_by_decl(+a: Index.At(7n), +c: Index.At(7n),
    +pe: {Core.row_parent(7n,Source.core_for(None{}),c) == Some{a} : Maybe<&2,Index.At(7n)>},
    +y: Candidate.Objects(2n),
    hcont: Structural.InContains(7n,Candidate.Objects(2n),Candidate.overlap_config(True{}),c,Candidate.obj_ctx(2n),y)) ->
    {y == Inr{Candidate.i2_0()} : Candidate.Objects(2n)}:
  match c:
    case Index.ZeroIndex{}:
      none_some_absurd(Index.At(7n),{y == Inr{Candidate.i2_0()} : Candidate.Objects(2n)},a,pe)
    case Index.NextIndex{Index.ZeroIndex{}}:
      s0_s1_absurd(2n,{y == Inr{Candidate.i2_0()} : Candidate.Objects(2n)},
        Equal.cong(Pair.LinkPair<Candidate.Objects(2n),Candidate.Objects(2n)>,Candidate.Objects(2n),
          Pair.left(Candidate.Objects(2n),Candidate.Objects(2n)),
          Pair.LinkPair{Candidate.obj_root(2n),Candidate.obj_ctx(2n)},
          Pair.LinkPair{Candidate.obj_ctx(2n),y},
          singleton_member_eq(Pair.LinkPair<Candidate.Objects(2n),Candidate.Objects(2n)>,
            Pair.LinkPair{Candidate.obj_root(2n),Candidate.obj_ctx(2n)},Pair.LinkPair{Candidate.obj_ctx(2n),y},hcont)))
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      Equal.sym(Candidate.Objects(2n),Inr{Candidate.i2_0()},y,
        Equal.cong(Pair.LinkPair<Candidate.Objects(2n),Candidate.Objects(2n)>,Candidate.Objects(2n),
          Pair.right(Candidate.Objects(2n),Candidate.Objects(2n)),
          Pair.LinkPair{Candidate.obj_ctx(2n),Inr{Candidate.i2_0()}},
          Pair.LinkPair{Candidate.obj_ctx(2n),y},
          singleton_member_eq(Pair.LinkPair<Candidate.Objects(2n),Candidate.Objects(2n)>,
            Pair.LinkPair{Candidate.obj_ctx(2n),Inr{Candidate.i2_0()}},Pair.LinkPair{Candidate.obj_ctx(2n),y},hcont)))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      empty_member_absurd(Pair.LinkPair<Candidate.Objects(2n),Candidate.Objects(2n)>,
        {y == Inr{Candidate.i2_0()} : Candidate.Objects(2n)},
        Pair.LinkPair{Candidate.obj_ctx(2n),y},hcont)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}:
      s0_s1_absurd(2n,{y == Inr{Candidate.i2_0()} : Candidate.Objects(2n)},
        Equal.cong(Pair.LinkPair<Candidate.Objects(2n),Candidate.Objects(2n)>,Candidate.Objects(2n),
          Pair.left(Candidate.Objects(2n),Candidate.Objects(2n)),
          Pair.LinkPair{Candidate.obj_root(2n),Candidate.obj_target(2n)},
          Pair.LinkPair{Candidate.obj_ctx(2n),y},
          singleton_member_eq(Pair.LinkPair<Candidate.Objects(2n),Candidate.Objects(2n)>,
            Pair.LinkPair{Candidate.obj_root(2n),Candidate.obj_target(2n)},Pair.LinkPair{Candidate.obj_ctx(2n),y},hcont)))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}:
      none_some_absurd(Index.At(7n),{y == Inr{Candidate.i2_0()} : Candidate.Objects(2n)},a,pe)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}:
      Equal.sym(Candidate.Objects(2n),Inr{Candidate.i2_0()},y,
        Equal.cong(Pair.LinkPair<Candidate.Objects(2n),Candidate.Objects(2n)>,Candidate.Objects(2n),
          Pair.right(Candidate.Objects(2n),Candidate.Objects(2n)),
          Pair.LinkPair{Candidate.obj_ctx(2n),Inr{Candidate.i2_0()}},
          Pair.LinkPair{Candidate.obj_ctx(2n),y},
          singleton_member_eq(Pair.LinkPair<Candidate.Objects(2n),Candidate.Objects(2n)>,
            Pair.LinkPair{Candidate.obj_ctx(2n),Inr{Candidate.i2_0()}},Pair.LinkPair{Candidate.obj_ctx(2n),y},hcont)))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}}}:
      Index.absurd({y == Inr{Candidate.i2_0()} : Candidate.Objects(2n)},emp)

def overlap_true_child_eq(
    w: Support.ChildObjectsFiber<7n,Candidate.Objects(2n),Core.core_family(7n,Source.core_for(None{})),
      Candidate.overlap_config(True{}),Source.d1(),Candidate.obj_ctx(2n)>) ->
    {Support.child_objects_obj(7n,Candidate.Objects(2n),Core.core_family(7n,Source.core_for(None{})),
       Candidate.overlap_config(True{}),Source.d1(),Candidate.obj_ctx(2n),w) ==
     Inr{Candidate.i2_0()} : Candidate.Objects(2n)}:
  match w:
    case Support.ChildObjectWitness{a,ha,c,pe,y,hcont}:
      overlap_true_child_eq_by_decl(a,c,pe,y,hcont)

def overlap_true_witness0() ->
    Support.ChildObjectsFiber<7n,Candidate.Objects(2n),Core.core_family(7n,Source.core_for(None{})),
      Candidate.overlap_config(True{}),Source.d1(),Candidate.obj_ctx(2n)>:
  Support.ChildObjectWitness{
    Source.d1(),
    Support.ancestor_refl(Index.At(7n),Core.core_family(7n,Source.core_for(None{})),Source.d1()),
    Source.d2(),{==},Inr{Candidate.i2_0()},
    singleton_member(Pair.LinkPair<Candidate.Objects(2n),Candidate.Objects(2n)>,
      Pair.LinkPair{Candidate.obj_ctx(2n),Inr{Candidate.i2_0()}})
  }

def overlap_true_back_batch_step(+q: Nat, +j: Index.At(1n), +jt: Finite.Vec(Index.At(1n),q),
    rec: Batch.BackwardAt(Unit,Unit,
      Support.ChildObjectsFiber<7n,Candidate.Objects(2n),Core.core_family(7n,Source.core_for(None{})),
        Candidate.overlap_config(True{}),Source.d1(),Candidate.obj_ctx(2n)>,
      Index.At(1n),
      Embedding.point(Support.ChildObjectsFiber<7n,Candidate.Objects(2n),Core.core_family(7n,Source.core_for(None{})),
        Candidate.overlap_config(True{}),Source.d1(),Candidate.obj_ctx(2n)>),
      Embedding.point(Index.At(1n)),
      Iso.Code{w => z => Unit},q,jt)) ->
    Batch.BackwardAt(Unit,Unit,
      Support.ChildObjectsFiber<7n,Candidate.Objects(2n),Core.core_family(7n,Source.core_for(None{})),
        Candidate.overlap_config(True{}),Source.d1(),Candidate.obj_ctx(2n)>,
      Index.At(1n),
      Embedding.point(Support.ChildObjectsFiber<7n,Candidate.Objects(2n),Core.core_family(7n,Source.core_for(None{})),
        Candidate.overlap_config(True{}),Source.d1(),Candidate.obj_ctx(2n)>),
      Embedding.point(Index.At(1n)),
      Iso.Code{w => z => Unit},1n+q,Finite.Cell{j,jt}):
  match rec:
    case (+ws,rels):
      (Finite.Cell{overlap_true_witness0(),ws},
       Finite.Cell{Iso.Rel{Iso.Witness{Unit{}},Ends.Ends{{==},{==}}},rels})

def overlap_true_back_batch(+len: Nat, +js: Finite.Vec(Index.At(1n),len)) ->
    Batch.BackwardAt(Unit,Unit,
      Support.ChildObjectsFiber<7n,Candidate.Objects(2n),Core.core_family(7n,Source.core_for(None{})),
        Candidate.overlap_config(True{}),Source.d1(),Candidate.obj_ctx(2n)>,
      Index.At(1n),
      Embedding.point(Support.ChildObjectsFiber<7n,Candidate.Objects(2n),Core.core_family(7n,Source.core_for(None{})),
        Candidate.overlap_config(True{}),Source.d1(),Candidate.obj_ctx(2n)>),
      Embedding.point(Index.At(1n)),
      Iso.Code{w => j => Unit},len,js):
  match len:
    case 0n: (Unit{},Unit{})
    case 1n+q:
      match js:
        case Finite.Cell{j,jt}:
          overlap_true_back_batch_step(q,j,jt,overlap_true_back_batch(q,jt))

def overlap_true_batched_iso() ->
    BatchedIso.Iso<Unit,Unit,
      Support.ChildObjectsFiber<7n,Candidate.Objects(2n),Core.core_family(7n,Source.core_for(None{})),
        Candidate.overlap_config(True{}),Source.d1(),Candidate.obj_ctx(2n)>,
      Index.At(1n),Candidate.Objects(2n),Index.At(1n),
      Embedding.point(Support.ChildObjectsFiber<7n,Candidate.Objects(2n),Core.core_family(7n,Source.core_for(None{})),
        Candidate.overlap_config(True{}),Source.d1(),Candidate.obj_ctx(2n)>),
      Embedding.point(Index.At(1n)),
      Support.child_objects_key(7n,Candidate.Objects(2n),Core.core_family(7n,Source.core_for(None{})),
        Candidate.overlap_config(True{}),Source.d1(),Candidate.obj_ctx(2n)),
      Fn.identity(Index.At(1n))>:
  BatchedIso.Iso{
    Iso.Code{w => j => Unit},
    len => ws =>
      subsingleton_to_one_batch(
        Support.ChildObjectsFiber<7n,Candidate.Objects(2n),Core.core_family(7n,Source.core_for(None{})),
          Candidate.overlap_config(True{}),Source.d1(),Candidate.obj_ctx(2n)>,
        len,ws),
    len => js => overlap_true_back_batch(len,js),
    w1 => w2 => z1 => z2 => same => r1 => r2 => idx1_eq(z1,z2),
    w1 => w2 => z1 => z2 => same => r1 => r2 =>
      Equal.trans(Candidate.Objects(2n),
        Support.child_objects_obj(7n,Candidate.Objects(2n),Core.core_family(7n,Source.core_for(None{})),
          Candidate.overlap_config(True{}),Source.d1(),Candidate.obj_ctx(2n),w1),
        Inr{Candidate.i2_0()},
        Support.child_objects_obj(7n,Candidate.Objects(2n),Core.core_family(7n,Source.core_for(None{})),
          Candidate.overlap_config(True{}),Source.d1(),Candidate.obj_ctx(2n),w2),
        overlap_true_child_eq(w1),
        Equal.sym(Candidate.Objects(2n),
          Support.child_objects_obj(7n,Candidate.Objects(2n),Core.core_family(7n,Source.core_for(None{})),
            Candidate.overlap_config(True{}),Source.d1(),Candidate.obj_ctx(2n),w2),
          Inr{Candidate.i2_0()},
          overlap_true_child_eq(w2)))
  }

def overlap_true_core_holds() ->
    Support.Holds(7n,Candidate.Objects(2n),Core.core_family(7n,Source.core_for(None{})),
      Candidate.overlap_config(True{}),Source.d1()):
  x => hx =>
    cast_group_in_range_x(7n,Candidate.Objects(2n),Core.core_family(7n,Source.core_for(None{})),
      Candidate.overlap_config(True{}),Source.d1(),Candidate.obj_ctx(2n),x,
      singleton_member_eq(Candidate.Objects(2n),Candidate.obj_ctx(2n),x,hx),
      Semantics.finite_bounds_at_of(7n,Candidate.Objects(2n),Source.core_for(None{}),
        Candidate.overlap_config(True{}),Source.d1(),Candidate.obj_ctx(2n),1n,
        overlap_true_batched_iso(),overlap_true_batched_iso(),(Unit{},Unit{})))

def OverlapCompiledSat(+share: Bool) -> Type:
  FormulaSatisfaction.At(
    Groups.GroupSymbols(Source.ast_xor(),Source.d0()),
    Groups.GroupVocabVertices(Source.ast_xor(),Source.d0(),Source.attachments_for(None{})),
    Groups.GroupVocabEdges(Source.ast_xor(),Source.d0(),Source.attachments_for(None{})),
    Occurrence.At(Source.ast_xor()),
    FamOcc.MapId<Occurrence.At(Source.ast_xor()),CompileFamily.family_code(Source.ast_xor(),Source.d0())>,
    Vertex.Code<Candidate.Objects(2n)>,Arrow.Code<Candidate.Objects(2n)>,
    Groups.group_meaning(Source.ast_xor(),Source.d0(),Source.attachments_for(None{}),Candidate.Objects(2n),authored7(None{},Candidate.Objects(2n))),
    Bridge.interpret_ast_code(Source.ast_xor(),Source.d0(),Candidate.Objects(2n),Candidate.overlap_config(share)),
    Groups.generated_group(Source.ast_xor(),Source.d0(),Source.attachments_for(None{}),Source.parent_gid(None{})))

def OverlapGluedSat(+share: Bool) -> Type:
  FormulaSatisfaction.At(
    Groups.GroupSymbols(Source.ast_xor(),Source.d0()),
    Groups.GroupVocabVertices(Source.ast_xor(),Source.d0(),Source.attachments_for(None{})),
    Groups.GroupVocabEdges(Source.ast_xor(),Source.d0(),Source.attachments_for(None{})),
    Occurrence.At(Source.ast_xor()),
    FamOcc.MapId<Occurrence.At(Source.ast_xor()),CompileFamily.family_code(Source.ast_xor(),Source.d0())>,
    Vertex.Code<Candidate.Objects(2n)>,Arrow.Code<Candidate.Objects(2n)>,
    Groups.group_meaning(Source.ast_xor(),Source.d0(),Source.attachments_for(None{}),Candidate.Objects(2n),authored7(None{},Candidate.Objects(2n))),
    Semantics.descend_groups(Source.ast_xor(),Source.d0(),Candidate.Objects(2n),Candidate.overlap_config(share)),
    Formula.translate(
      Groups.GroupSymbols(Source.ast_xor(),Source.d0()),
      Groups.GroupVocabVertices(Source.ast_xor(),Source.d0(),Source.attachments_for(None{})),
      Groups.GroupVocabEdges(Source.ast_xor(),Source.d0(),Source.attachments_for(None{})),
      Occurrence.At(Source.ast_xor()),
      FamOcc.MapId<Occurrence.At(Source.ast_xor()),CompileFamily.family_code(Source.ast_xor(),Source.d0())>,
      Occurrence.At(Source.ast_xor()),
      FamOcc.MapId<Occurrence.At(Source.ast_xor()),CompileFamily.family_code(Source.ast_xor(),Source.d0())>,
      Groups.generated_group(Source.ast_xor(),Source.d0(),Source.attachments_for(None{}),Source.parent_gid(None{})),
      Groups.group_label(Source.ast_xor(),Source.d0())))

def OverlapGluedCert(+share: Bool) -> Type:
  Semantics.Certificate<Occurrence.At(Source.ast_xor()),Candidate.Objects(2n),
    CompileFamily.family_code(Source.ast_xor(),Source.d0()),Source.parent_gid(None{}),
    Semantics.glued_group_diagram(Source.ast_xor(),Source.d0(),Candidate.Objects(2n),
      Semantics.descend_groups(Source.ast_xor(),Source.d0(),Candidate.Objects(2n),Candidate.overlap_config(share)),
      Source.d1())>

def overlap_true_compiled() -> OverlapCompiledSat(True{}):
  Semantics.generated_group_of(Source.ast_xor(),Source.d0(),Source.attachments_for(None{}),
    Candidate.Objects(2n),authored7(None{},Candidate.Objects(2n)),
    Candidate.overlap_config(True{}),Source.parent_gid(None{}),
    overlap_ast_bct(True{}),
    core_holds_to_ast_holds(Source.ast_xor(),Source.d0(),Candidate.Objects(2n),
      Candidate.overlap_config(True{}),Source.d1(),overlap_true_core_holds()))

def overlap_true_glued() -> OverlapGluedSat(True{}):
  Semantics.descended_group_of(Source.ast_xor(),Source.d0(),Source.attachments_for(None{}),
    Candidate.Objects(2n),authored7(None{},Candidate.Objects(2n)),
    Candidate.overlap_config(True{}),Source.parent_gid(None{}),
    overlap_ast_bct(True{}),
    core_holds_to_ast_holds(Source.ast_xor(),Source.d0(),Candidate.Objects(2n),
      Candidate.overlap_config(True{}),Source.d1(),overlap_true_core_holds()))

# share = False{}: TWO distinct child objects Inr{i2_0()} (in d2) and Inr{i2_1()} (in d6) -> Upper(..., 1n) fails!
def overlap_false_w0() ->
    Support.ChildObjectsFiber<7n,Candidate.Objects(2n),Core.core_family(7n,Source.core_for(None{})),
      Candidate.overlap_config(False{}),Source.d1(),Candidate.obj_ctx(2n)>:
  Support.ChildObjectWitness{
    Source.d1(),
    Support.ancestor_refl(Index.At(7n),Core.core_family(7n,Source.core_for(None{})),Source.d1()),
    Source.d2(),{==},Inr{Candidate.i2_0()},
    singleton_member(Pair.LinkPair<Candidate.Objects(2n),Candidate.Objects(2n)>,
      Pair.LinkPair{Candidate.obj_ctx(2n),Inr{Candidate.i2_0()}})
  }

def overlap_false_w1() ->
    Support.ChildObjectsFiber<7n,Candidate.Objects(2n),Core.core_family(7n,Source.core_for(None{})),
      Candidate.overlap_config(False{}),Source.d1(),Candidate.obj_ctx(2n)>:
  +fam: Family.Code<Index.At(7n)> = Core.core_family(7n,Source.core_for(None{}))
  Support.ChildObjectWitness{
    Source.d5(),
    Support.ancestor_tail(Index.At(7n),fam,Source.d1(),Source.d1(),Source.d5(),
      Support.ancestor_refl(Index.At(7n),fam,Source.d1()),{==}),
    Source.d6(),{==},Inr{Candidate.i2_1()},
    singleton_member(Pair.LinkPair<Candidate.Objects(2n),Candidate.Objects(2n)>,
      Pair.LinkPair{Candidate.obj_ctx(2n),Inr{Candidate.i2_1()}})
  }

def two_distinct_in_upper_one_step(-H: Data, -U: Data, +key: Fn.Code<H,U>,
    +rel: Iso.Code<H,Index.At(1n)>, +w0: H, +w1: H,
    distinct: Key.Same(H,U,key,w0,w1) -> Empty,
    rinto: Iso.Into(Unit,Unit,H,Index.At(1n),U,Index.At(1n),
      Embedding.point(H),Embedding.point(Index.At(1n)),key,Fn.identity(Index.At(1n)),rel),
    fres: Batch.ForwardAt(Unit,Unit,H,Index.At(1n),
      Embedding.point(H),Embedding.point(Index.At(1n)),rel,2n,Finite.Cell{w0,Finite.Cell{w1,Unit{}}})) -> Empty:
  match fres:
    case (Finite.Cell{z0,Finite.Cell{z1,Unit{}}},Finite.Cell{r0,Finite.Cell{r1,Unit{}}}):
      distinct(rinto(w0,w1,z0,z1,idx1_eq(z0,z1),r0,r1))

def two_distinct_in_upper_one_absurd(-H: Data, -U: Data, +key: Fn.Code<H,U>,
    +w0: H, +w1: H,
    distinct: Key.Same(H,U,key,w0,w1) -> Empty,
    upper1: Embedding.Embedding<H,Index.At(1n),U,Index.At(1n),key,Fn.identity(Index.At(1n))>) -> Empty:
  match upper1:
    case Embedding.Embedding{rel,forth,rout,rinto}:
      two_distinct_in_upper_one_step(H,U,key,rel,w0,w1,distinct,rinto,
        forth(2n,Finite.Cell{w0,Finite.Cell{w1,Unit{}}}))

def overlap_false_holds_box_rejected(
    gbox: Support.GroupInRange(Index.At(7n),
      Support.ChildObjectsFiber<7n,Candidate.Objects(2n),Core.core_family(7n,Source.core_for(None{})),
        Candidate.overlap_config(False{}),Source.d1(),Candidate.obj_ctx(2n)>,
      Candidate.Objects(2n),Core.core_family(7n,Source.core_for(None{})),Source.d1(),
      Support.child_objects_key(7n,Candidate.Objects(2n),Core.core_family(7n,Source.core_for(None{})),
        Candidate.overlap_config(False{}),Source.d1(),Candidate.obj_ctx(2n)))) -> Empty:
  match gbox:
    case Support.GroupRangeBox{(lo,hi)}:
      two_distinct_in_upper_one_absurd(
        Support.ChildObjectsFiber<7n,Candidate.Objects(2n),Core.core_family(7n,Source.core_for(None{})),
          Candidate.overlap_config(False{}),Source.d1(),Candidate.obj_ctx(2n)>,
        Candidate.Objects(2n),
        Support.child_objects_key(7n,Candidate.Objects(2n),Core.core_family(7n,Source.core_for(None{})),
          Candidate.overlap_config(False{}),Source.d1(),Candidate.obj_ctx(2n)),
        overlap_false_w0(),
        overlap_false_w1(),
        shared_target_distinct_occurrences,
        hi)

def overlap_false_holds_rejected(
    holds: Support.Holds(7n,Candidate.Objects(2n),Core.core_family(7n,Source.core_for(None{})),
      Candidate.overlap_config(False{}),Source.d1())) -> Empty:
  overlap_false_holds_box_rejected(
    holds(Candidate.obj_ctx(2n),singleton_member(Candidate.Objects(2n),Candidate.obj_ctx(2n))))

def overlap_false_glued_cert_rejected(cert: OverlapGluedCert(False{})) -> Empty:
  overlap_false_holds_rejected(
    ast_holds_to_core_holds(Source.ast_xor(),Source.d0(),Candidate.Objects(2n),
      Candidate.overlap_config(False{}),Source.d1(),
      Semantics.descended_group_cert_to(Source.ast_xor(),Source.d0(),Candidate.Objects(2n),
        Candidate.overlap_config(False{}),Source.parent_gid(None{}),
        overlap_ast_bct(False{}),cert)))

def overlap_verdict(+share: Bool) -> Nat:
  match share:
    case True{}: 1n
    case False{}: 0n

def selected_overlap_verdict() -> Nat:
  overlap_verdict(Candidate.preserve_shared_identity())

# ============================================================================
# Section 6: Zero-Arrow Concrete Groups (Clafer.Compile.EmptyGroupExamples)
# ============================================================================

def no_child_of_all_parent_none_gen(-C: Data, +fam: Family.Code<C>, +p: C,
    all_none: @+c: C -> Family.ParentAt(C,fam,c,None{}),
    ch: Support.Child<C,fam,p>) -> Empty:
  match fam:
    case Family.Code{root,Fn.Code{lookup}}:
      match ch:
        case Support.ChildNode{anc,decl,pe}:
          +decl: C = decl
          +a: C = Support.anc_val(C,Family.Code{root,Fn.Code{lookup}},p,anc)
          none_some_absurd(C,Empty,a,
            Equal.trans(Maybe<&2,C>,None{},Family.parent(C,lookup(decl)),Some{a},
              Equal.sym(Maybe<&2,C>,Family.parent(C,lookup(decl)),None{},all_none(decl)),pe))

def empty_core_parent_none(+gc: Syntax.GroupCard, +c: Index.At(1n)) ->
    Family.ParentAt(Index.At(1n),Core.core_family(1n,Source.empty_core(gc)),c,None{}):
  match c:
    case Index.ZeroIndex{}: {==}
    case Index.NextIndex{emp}:
      Index.absurd(Family.ParentAt(Index.At(1n),Core.core_family(1n,Source.empty_core(gc)),
        Index.NextIndex{emp},None{}),emp)

def empty_inventory_no_child(+gc: Syntax.GroupCard,
    ch: Support.Child<Index.At(1n),Core.core_family(1n,Source.empty_core(gc)),Source.e0()>) -> Empty:
  no_child_of_all_parent_none_gen(Index.At(1n),
    Core.core_family(1n,Source.empty_core(gc)),Source.e0(),
    c => empty_core_parent_none(gc,c),ch)

def no_edge_of_all_parent_super_none_gen(-C: Data, +fam: Family.Code<C>, +p: C,
    all_pnone: @+c: C -> Family.ParentAt(C,fam,c,None{}),
    all_snone: @+c: C -> Family.SuperAt(C,fam,c,None{}),
    e: Support.Edge<C,fam,p>) -> Empty:
  match fam:
    case Family.Code{root,Fn.Code{lookup}}:
      match e:
        case Support.HeadEdge{ch}:
          no_child_of_all_parent_none_gen(C,Family.Code{root,Fn.Code{lookup}},p,all_pnone,ch)
        case Support.InclusionEdge{s,t,h}:
          +sv: C = Support.anc_val(C,Family.Code{root,Fn.Code{lookup}},p,s)
          +tv: C = Support.anc_val(C,Family.Code{root,Fn.Code{lookup}},p,t)
          none_some_absurd(C,Empty,tv,
            Equal.trans(Maybe<&2,C>,None{},Family.super(C,lookup(sv)),Some{tv},
              Equal.sym(Maybe<&2,C>,Family.super(C,lookup(sv)),None{},all_snone(sv)),h))

def empty_ast_parent_none(+gc: Syntax.GroupCard, +c: Index.At(1n)) ->
    Family.ParentAt(Index.At(1n),CompileFamily.family_code(Source.empty_ast(gc),Source.e0()),c,None{}):
  match c:
    case Index.ZeroIndex{}: {==}
    case Index.NextIndex{emp}:
      Index.absurd(Family.ParentAt(Index.At(1n),CompileFamily.family_code(Source.empty_ast(gc),Source.e0()),
        Index.NextIndex{emp},None{}),emp)

def empty_ast_super_none(+gc: Syntax.GroupCard, +c: Index.At(1n)) ->
    Family.SuperAt(Index.At(1n),CompileFamily.family_code(Source.empty_ast(gc),Source.e0()),c,None{}):
  match c:
    case Index.ZeroIndex{}: {==}
    case Index.NextIndex{emp}:
      Index.absurd(Family.SuperAt(Index.At(1n),CompileFamily.family_code(Source.empty_ast(gc),Source.e0()),
        Index.NextIndex{emp},None{}),emp)

def empty_ast_inventory_no_child(+gc: Syntax.GroupCard,
    ch: Support.Child<Occurrence.At(Source.empty_ast(gc)),
      CompileFamily.family_code(Source.empty_ast(gc),Source.e0()),Source.e0()>) -> Empty:
  no_child_of_all_parent_none_gen(Index.At(1n),
    CompileFamily.family_code(Source.empty_ast(gc),Source.e0()),Source.e0(),
    c => empty_ast_parent_none(gc,c),ch)

def empty_no_support_arrows(+gc: Syntax.GroupCard,
    e: Support.Edge<Occurrence.At(Source.empty_ast(gc)),
      CompileFamily.family_code(Source.empty_ast(gc),Source.e0()),Source.e0()>) -> Empty:
  no_edge_of_all_parent_super_none_gen(Index.At(1n),
    CompileFamily.family_code(Source.empty_ast(gc),Source.e0()),Source.e0(),
    c => empty_ast_parent_none(gc,c),
    c => empty_ast_super_none(gc,c),e)

def empty_ast_ref_basic(+gc: Syntax.GroupCard, +c: Index.At(1n)) ->
    Family.ReferenceAt(Index.At(1n),CompileFamily.family_code(Source.empty_ast(gc),Source.e0()),c,FamilyRef.Basic{}):
  match c:
    case Index.ZeroIndex{}: {==}
    case Index.NextIndex{emp}:
      Index.absurd(Family.ReferenceAt(Index.At(1n),CompileFamily.family_code(Source.empty_ast(gc),Source.e0()),
        Index.NextIndex{emp},FamilyRef.Basic{}),emp)

def map_slots_empty_absurd(slot: Slots.MapSlots<Empty,Empty>) -> Empty:
  match slot:
    case Slots.HeadMap{emp}: emp
    case Slots.ParentMap{emp}: emp
    case Slots.DereferenceMap{emp}: emp
    case Slots.TargetMap{emp1,emp2}: emp1

def no_map_id_poly(-C: Data, +fam: Family.Code<C>,
    no_par: @+c: C -> Family.ParentAt(C,fam,c,None{}),
    no_ref: @+c: C -> Family.ReferenceAt(C,fam,c,FamilyRef.Basic{}),
    no_sup: @+c: C -> Family.SuperAt(C,fam,c,None{}),
    m: FamOcc.MapId<C,fam>) -> Empty:
  match fam:
    case Family.Code{root,Fn.Code{lookup}}:
      match m:
        case FamOcc.Ordinary{c,Family.MapBox{slot}}:
          +c: C = c
          +hp: {Family.parent(C,lookup(c)) == None{} : Maybe<&2,C>} = no_par(c)
          +hr: {Family.reference(C,lookup(c)) == FamilyRef.Basic{} : FamilyRef.Reference<C>} = no_ref(c)
          +slot1: Slots.MapSlots<Empty,
            Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,lookup(c)))))> =
            %hp : Slots.MapSlots<Slots.Enabled(FamilyRef.present(C,_)),
              Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,lookup(c)))))>
            slot
          +slot2: Slots.MapSlots<Empty,Empty> =
            %hr : Slots.MapSlots<Empty,Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,_)))>
            slot1
          map_slots_empty_absurd(slot2)
        case FamOcc.Inclusion{c,FamOcc.SelectedBox{sel}}:
          +c: C = c
          +hs: {Family.super(C,lookup(c)) == None{} : Maybe<&2,C>} = no_sup(c)
          %hs : FamOcc.Selected(C,lookup,c,_)
          sel

def empty_no_role_maps(+gc: Syntax.GroupCard,
    m: FamOcc.MapId<Occurrence.At(Source.empty_ast(gc)),
      CompileFamily.family_code(Source.empty_ast(gc),Source.e0())>) -> Empty:
  no_map_id_poly(Index.At(1n),
    CompileFamily.family_code(Source.empty_ast(gc),Source.e0()),
    c => empty_ast_parent_none(gc,c),
    c => empty_ast_ref_basic(gc,c),
    c => empty_ast_super_none(gc,c),
    m)

def empty_contains_typed_at(+gc: Syntax.GroupCard, +b: Bool, +d: Index.At(1n),
    +p: Unit, +x: Unit,
    hcont: Structural.InContains(1n,Unit,Candidate.empty_config(b),d,p,x)) ->
    Structural.InHead(1n,Unit,Candidate.empty_config(b),d,x) &
    (&p0: Index.At(1n) -> ({Core.row_parent(1n,Source.empty_core(gc),d) == Some{p0} : Maybe<&2,Index.At(1n)>} &
      Structural.InHead(1n,Unit,Candidate.empty_config(b),p0,p))):
  match d:
    case Index.ZeroIndex{}:
      empty_member_absurd(Pair.LinkPair<Unit,Unit>,
        Structural.InHead(1n,Unit,Candidate.empty_config(b),Source.e0(),x) &
        (&p0: Index.At(1n) -> ({Core.row_parent(1n,Source.empty_core(gc),Source.e0()) == Some{p0} : Maybe<&2,Index.At(1n)>} &
          Structural.InHead(1n,Unit,Candidate.empty_config(b),p0,p))),
        Pair.LinkPair{p,x},hcont)
    case Index.NextIndex{emp}:
      Index.absurd(
        Structural.InHead(1n,Unit,Candidate.empty_config(b),Index.NextIndex{emp},x) &
        (&p0: Index.At(1n) -> ({Core.row_parent(1n,Source.empty_core(gc),Index.NextIndex{emp}) == Some{p0} : Maybe<&2,Index.At(1n)>} &
          Structural.InHead(1n,Unit,Candidate.empty_config(b),p0,p))),
        emp)

def empty_deref_typed_at(+gc: Syntax.GroupCard, +b: Bool, +d: Index.At(1n),
    +x: Unit, +t: Unit,
    hderef: Structural.InDeref(1n,Unit,Candidate.empty_config(b),d,x,t)) ->
    Structural.InHead(1n,Unit,Candidate.empty_config(b),d,x) &
    (&t0: Index.At(1n) -> ({Core.row_target(1n,Source.empty_core(gc),d) == Some{t0} : Maybe<&2,Index.At(1n)>} &
      Structural.InHead(1n,Unit,Candidate.empty_config(b),t0,t))):
  match d:
    case Index.ZeroIndex{}:
      empty_member_absurd(Pair.LinkPair<Unit,Unit>,
        Structural.InHead(1n,Unit,Candidate.empty_config(b),Source.e0(),x) &
        (&t0: Index.At(1n) -> ({Core.row_target(1n,Source.empty_core(gc),Source.e0()) == Some{t0} : Maybe<&2,Index.At(1n)>} &
          Structural.InHead(1n,Unit,Candidate.empty_config(b),t0,t))),
        Pair.LinkPair{x,t},hderef)
    case Index.NextIndex{emp}:
      Index.absurd(
        Structural.InHead(1n,Unit,Candidate.empty_config(b),Index.NextIndex{emp},x) &
        (&t0: Index.At(1n) -> ({Core.row_target(1n,Source.empty_core(gc),Index.NextIndex{emp}) == Some{t0} : Maybe<&2,Index.At(1n)>} &
          Structural.InHead(1n,Unit,Candidate.empty_config(b),t0,t))),
        emp)

def empty_typed(+gc: Syntax.GroupCard, +b: Bool) ->
    Structural.Typed(1n,Unit,Source.empty_core(gc),Candidate.empty_config(b)):
  (d => p => x => hcont => empty_contains_typed_at(gc,b,d,p,x,hcont),
   d => x => t => hderef => empty_deref_typed_at(gc,b,d,x,t,hderef))

def empty_typed_copies(+gc: Syntax.GroupCard, +b: Bool, +len: Nat) ->
    Structural.Copies(len,Structural.Typed(1n,Unit,Source.empty_core(gc),Candidate.empty_config(b))):
  match len:
    case 0n: Unit{}
    case 1n+q: (empty_typed(gc,b),empty_typed_copies(gc,b,q))

def empty_ast_bct(+gc: Syntax.GroupCard, +b: Bool) ->
    Semantics.BatchChildTyped(1n,Unit,CompileFamily.family_code(Source.empty_ast(gc),Source.e0()),
      Candidate.empty_config(b),Source.e0()):
  x => len => ws =>
    build_bct_vec(1n,Unit,Source.empty_core(gc),
      CompileFamily.family_code(Source.empty_ast(gc),Source.e0()),
      Candidate.empty_config(b),Source.e0(),x,
      q => empty_typed_copies(gc,b,q),
      q => ast_pcast_copies(Source.empty_ast(gc),Source.e0(),q),
      len,ws)

def EmptyGluedSat(+gc: Syntax.GroupCard, +b: Bool) -> Type:
  FormulaSatisfaction.At(
    Groups.GroupSymbols(Source.empty_ast(gc),Source.e0()),
    Groups.GroupVocabVertices(Source.empty_ast(gc),Source.e0(),Source.empty_attachments(gc)),
    Groups.GroupVocabEdges(Source.empty_ast(gc),Source.e0(),Source.empty_attachments(gc)),
    Occurrence.At(Source.empty_ast(gc)),
    FamOcc.MapId<Occurrence.At(Source.empty_ast(gc)),CompileFamily.family_code(Source.empty_ast(gc),Source.e0())>,
    Vertex.Code<Unit>,Arrow.Code<Unit>,
    Groups.group_meaning(Source.empty_ast(gc),Source.e0(),Source.empty_attachments(gc),Unit,authored1(gc,Unit)),
    Semantics.descend_groups(Source.empty_ast(gc),Source.e0(),Unit,Candidate.empty_config(b)),
    Formula.translate(
      Groups.GroupSymbols(Source.empty_ast(gc),Source.e0()),
      Groups.GroupVocabVertices(Source.empty_ast(gc),Source.e0(),Source.empty_attachments(gc)),
      Groups.GroupVocabEdges(Source.empty_ast(gc),Source.e0(),Source.empty_attachments(gc)),
      Occurrence.At(Source.empty_ast(gc)),
      FamOcc.MapId<Occurrence.At(Source.empty_ast(gc)),CompileFamily.family_code(Source.empty_ast(gc),Source.e0())>,
      Occurrence.At(Source.empty_ast(gc)),
      FamOcc.MapId<Occurrence.At(Source.empty_ast(gc)),CompileFamily.family_code(Source.empty_ast(gc),Source.e0())>,
      Groups.generated_group(Source.empty_ast(gc),Source.e0(),Source.empty_attachments(gc),Source.empty_gid(gc)),
      Groups.group_label(Source.empty_ast(gc),Source.e0())))

def EmptyGluedCert(+gc: Syntax.GroupCard, +b: Bool) -> Type:
  Semantics.Certificate<Occurrence.At(Source.empty_ast(gc)),Unit,
    CompileFamily.family_code(Source.empty_ast(gc),Source.e0()),Source.empty_gid(gc),
    Semantics.glued_group_diagram(Source.empty_ast(gc),Source.e0(),Unit,
      Semantics.descend_groups(Source.empty_ast(gc),Source.e0(),Unit,Candidate.empty_config(b)),
      Source.e0())>

def empty_context_xor_glued() -> EmptyGluedSat(Syntax.Xor{},False{}):
  Semantics.descended_group_of(Source.empty_ast(Syntax.Xor{}),Source.e0(),
    Source.empty_attachments(Syntax.Xor{}),Unit,authored1(Syntax.Xor{},Unit),
    Candidate.empty_config(False{}),Source.empty_gid(Syntax.Xor{}),
    empty_ast_bct(Syntax.Xor{},False{}),
    core_holds_to_ast_holds(Source.empty_ast(Syntax.Xor{}),Source.e0(),Unit,
      Candidate.empty_config(False{}),Source.e0(),
      Semantics.empty_holds_of(1n,Unit,Source.empty_core(Syntax.Xor{}),Candidate.empty_config(False{}),
        Source.e0(),
        x => ch => empty_inventory_no_child(Syntax.Xor{},ch),
        x => ch => empty_inventory_no_child(Syntax.Xor{},ch),
        x => hx =>
          empty_member_absurd(Unit,
            AbstractMultiplicity.CountInRange(Defaults.one(),0n),
            x,hx))))

def inhabited_context_xor_glued_cert_rejected(cert: EmptyGluedCert(Syntax.Xor{},True{})) -> Empty:
  fst_empty(
    Semantics.empty_holds_to(1n,Unit,Source.empty_core(Syntax.Xor{}),Candidate.empty_config(True{}),
      Source.e0(),
      x => ch => empty_inventory_no_child(Syntax.Xor{},ch),
      x => ch => empty_inventory_no_child(Syntax.Xor{},ch),
      ast_holds_to_core_holds(Source.empty_ast(Syntax.Xor{}),Source.e0(),Unit,
        Candidate.empty_config(True{}),Source.e0(),
        Semantics.descended_group_cert_to(Source.empty_ast(Syntax.Xor{}),Source.e0(),Unit,
          Candidate.empty_config(True{}),Source.empty_gid(Syntax.Xor{}),
          empty_ast_bct(Syntax.Xor{},True{}),cert)))(
      Unit{},singleton_member(Unit,Unit{})))

def inhabited_context_zero_allowed_glued(+gc: Syntax.GroupCard,
    cnt0: @+u: Unit -> AbstractMultiplicity.CountInRange(Defaults.group_range(gc),0n)) ->
    EmptyGluedSat(gc,True{}):
  Semantics.descended_group_of(Source.empty_ast(gc),Source.e0(),
    Source.empty_attachments(gc),Unit,authored1(gc,Unit),
    Candidate.empty_config(True{}),Source.empty_gid(gc),
    empty_ast_bct(gc,True{}),
    core_holds_to_ast_holds(Source.empty_ast(gc),Source.e0(),Unit,
      Candidate.empty_config(True{}),Source.e0(),
      Semantics.empty_holds_of(1n,Unit,Source.empty_core(gc),Candidate.empty_config(True{}),
        Source.e0(),
        x => ch => empty_inventory_no_child(gc,ch),
        x => ch => empty_inventory_no_child(gc,ch),
        x => hx => cnt0(Unit{}))))

def inhabited_context_opt_glued() -> EmptyGluedSat(Syntax.Opt{},True{}):
  inhabited_context_zero_allowed_glued(Syntax.Opt{},u => Unit{})

def inhabited_context_mux_glued() -> EmptyGluedSat(Syntax.Mux{},True{}):
  inhabited_context_zero_allowed_glued(Syntax.Mux{},u => (Unit{},Unit{}))

def inhabited_context_zero_glued() -> EmptyGluedSat(Syntax.Numeric{Source.range_0_0()},True{}):
  inhabited_context_zero_allowed_glued(Syntax.Numeric{Source.range_0_0()},u => (Unit{},Unit{}))
