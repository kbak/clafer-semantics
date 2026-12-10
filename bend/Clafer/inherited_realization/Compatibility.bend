import Base
import ./Core.bend as Core
import ../structural_semantics/Core.bend as EffCore
import ../structural_semantics/Structural.bend as Structural
import ../structural_semantics/Bridge.bend as Bridge
import ../compile_groups/Support.bend as GroupSupport
import ../compile_groups/Semantics.bend as GroupSemantics
import ../compile_structure/Family.bend as CompileFamily
import ../syntax/Data.bend as Syntax
import ../syntax/Defaults.bend as Defaults
import ../syntax/Traversal.bend as Traversal
import ../validity/Occurrence.bend as Occurrence
import ../mcs_family/Reference.bend as FamilyRef
import ../mcs_family/Family.bend as Family
import ../../DPGraph/admitted/Span.bend as Ends
import ../../DPGraph/isomorphism/Iso.bend as Iso
import ../../DPGraph/multiplicity/Batch.bend as Batch
import ../../DPGraph/multiplicity/Embedding.bend as Embedding
import ../../DPGraph/multiplicity/Finite.bend as Finite
import ../../DPGraph/multiplicity/Range.bend as Range
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Builtin

# SoSyM §5.3.4–5, §5.5 and Appendix 6 (Clafer.Semantics.RealizationCompatibility):
# Compatibility of selected inherited realization with the guarded Supported
# structural checker (strict_ancestor_abstract, guarded_flags, guarded_groups,
# guarded_compatibility, and supported_input_compatibility).

def fst_data(-A: Data, -B: Data, pair: A & B) -> A:
  match pair:
    case (a,b): a

# ============================================================================
# Section 1: Strict Ancestor Abstractness & Guarded Flag Coincidence
# ============================================================================

def strict_chain_edge_gen(-C: Data, +fam: Family.Code<C>, +p: C, +a: C,
    +ch: GroupSupport.SuperChain<C,fam>,
    hs: {GroupSupport.chain_start(C,fam,ch) == p : C},
    he: {GroupSupport.chain_end(C,fam,ch) == a : C},
    hne: {a == p : C} -> Empty) ->
    (&x: C -> Family.SuperAt(C,fam,x,Some{a})):
  match ch:
    case GroupSupport.ChainEnd{node}:
      Index.absurd(&x: C -> Family.SuperAt(C,fam,x,Some{a}),
        hne(Equal.trans(C,a,node,p,Equal.sym(C,node,a,he),hs)))
    case GroupSupport.ChainTail{prev,nxt,edge}:
      +prev: GroupSupport.SuperChain<C,fam> = prev
      +x: C = GroupSupport.chain_end(C,fam,prev)
      +edge_a: Family.SuperAt(C,fam,x,Some{a}) =
        (%he : Family.SuperAt(C,fam,x,Some{_})
         edge)
      (x,edge_a)

def strict_ancestor_edge_gen(-C: Data, +fam: Family.Code<C>, +p: C, +a: C,
    path: GroupSupport.Ancestor<C,fam,p,a>,
    hne: {a == p : C} -> Empty) ->
    (&x: C -> Family.SuperAt(C,fam,x,Some{a})):
  match path:
    case GroupSupport.Ancestor{ch,hs,he}:
      strict_chain_edge_gen(C,fam,p,a,ch,hs,he,hne)

def strict_ancestor_abstract_use(+n: Nat, +eff: EffCore.Core<n>,
    +sup: EffCore.Supported<n,eff>, +a: Index.At(n),
    wit: &x: Index.At(n) -> Family.SuperAt(Index.At(n),EffCore.core_family(n,eff),x,Some{a})) ->
    {EffCore.row_abstract(n,eff,a) == True{} : Bool}:
  match wit:
    case (+x,edge):
      fst_data(
        {EffCore.row_abstract(n,eff,a) == True{} : Bool},
        {EffCore.row_ref(n,eff,x) == FamilyRef.Basic{} : FamilyRef.Reference<Index.At(n)>},
        EffCore.supported_super(n,eff,sup,x,a,edge))

# [proof->req~clafer-inherited-realization~1]
def strict_ancestor_abstract(+n: Nat, +eff: EffCore.Core<n>,
    +sup: EffCore.Supported<n,eff>,
    +p: Index.At(n), +a: Index.At(n),
    path: GroupSupport.Ancestor<Index.At(n),EffCore.core_family(n,eff),p,a>,
    hne: {a == p : Index.At(n)} -> Empty) ->
    {EffCore.row_abstract(n,eff,a) == True{} : Bool}:
  strict_ancestor_abstract_use(n,eff,sup,a,
    strict_ancestor_edge_gen(Index.At(n),EffCore.core_family(n,eff),p,a,path,hne))

def guarded_flags_step(+n: Nat, +m: Core.Core<n>,
    exp_ok: @+d: Index.At(n) -> {Core.explicit_abstract_at(n,m,d) == True{} : Bool} ->
      ({EffCore.row_abstract(n,Core.eff(n,m),d) == True{} : Bool} &
       {EffCore.row_parent(n,Core.eff(n,m),d) == None{} : Maybe<&2,Index.At(n)>}),
    par_none_exp: @+d: Index.At(n) ->
      {EffCore.row_parent(n,Core.eff(n,m),d) == None{} : Maybe<&2,Index.At(n)>} ->
      {EffCore.row_abstract(n,Core.eff(n,m),d) == True{} : Bool} ->
      {Core.explicit_abstract_at(n,m,d) == True{} : Bool},
    +sup: EffCore.Supported<n,Core.eff(n,m)>,
    +d: Index.At(n),
    +ra: Bool, +hra: {EffCore.row_abstract(n,Core.eff(n,m),d) == ra : Bool},
    +ea: Bool, +hea: {Core.explicit_abstract_at(n,m,d) == ea : Bool}) ->
    {Core.explicit_abstract_at(n,m,d) == EffCore.row_abstract(n,Core.eff(n,m),d) : Bool}:
  match ra:
    case True{}:
      +hpar: {EffCore.row_parent(n,Core.eff(n,m),d) == None{} : Maybe<&2,Index.At(n)>} =
        EffCore.supported_abstract_parent_none(n,Core.eff(n,m),sup,d,hra)
      Equal.trans(Bool,
        Core.explicit_abstract_at(n,m,d),True{},EffCore.row_abstract(n,Core.eff(n,m),d),
        par_none_exp(d,hpar,hra),
        Equal.sym(Bool,EffCore.row_abstract(n,Core.eff(n,m),d),True{},hra))
    case False{}:
      match ea:
        case False{}:
          Equal.trans(Bool,
            Core.explicit_abstract_at(n,m,d),False{},EffCore.row_abstract(n,Core.eff(n,m),d),
            hea,Equal.sym(Bool,EffCore.row_abstract(n,Core.eff(n,m),d),False{},hra))
        case True{}:
          +habs_t: {EffCore.row_abstract(n,Core.eff(n,m),d) == True{} : Bool} =
            fst_data(
              {EffCore.row_abstract(n,Core.eff(n,m),d) == True{} : Bool},
              {EffCore.row_parent(n,Core.eff(n,m),d) == None{} : Maybe<&2,Index.At(n)>},
              exp_ok(d,hea))
          Index.absurd(
            {Core.explicit_abstract_at(n,m,d) == EffCore.row_abstract(n,Core.eff(n,m),d) : Bool},
            Logic.false_true(Equal.trans(Bool,False{},EffCore.row_abstract(n,Core.eff(n,m),d),True{},
              Equal.sym(Bool,EffCore.row_abstract(n,Core.eff(n,m),d),False{},hra),
              habs_t)))

# [proof->req~clafer-inherited-realization~1]
def guarded_flags(+n: Nat, +m: Core.Core<n>,
    selected: Core.Selected(n,m),
    +sup: EffCore.Supported<n,Core.eff(n,m)>,
    +d: Index.At(n)) ->
    {Core.explicit_abstract_at(n,m,d) == EffCore.row_abstract(n,Core.eff(n,m),d) : Bool}:
  match selected:
    case (exp_ok,(par_none_exp,rest)):
      guarded_flags_step(n,m,exp_ok,par_none_exp,sup,d,
        EffCore.row_abstract(n,Core.eff(n,m),d),{==},
        Core.explicit_abstract_at(n,m,d),{==})

# Finite boolean reflection for pointwise flag equality (reusable across Abstracts and Groups).
def bool_eq(+a: Bool, +b: Bool) -> Bool:
  match a:
    case True{}: b
    case False{}: Bool.not(b)

def bool_eq_refl(+a: Bool) -> {bool_eq(a,a) == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: {==}

def bool_eq_complete(+a: Bool, -b: Bool, eq: {a == b : Bool}) -> {bool_eq(a,b) == True{} : Bool}:
  %eq : {bool_eq(a,_) == True{} : Bool}
  bool_eq_refl(a)

def bool_eq_sound(+a: Bool, +b: Bool, h: {bool_eq(a,b) == True{} : Bool}) -> {a == b : Bool}:
  match a:
    case True{}: Equal.sym(Bool,b,True{},h)
    case False{}: Equal.sym(Bool,b,False{},EffCore.not_true_to_false(b,h))

def flags_eq_vec(+k: Nat, +n: Nat, +m: Core.Core<n>,
    +ds: Finite.Vec(Index.At(n),k)) -> Finite.Vec(Bool,k):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match ds:
        case Finite.Cell{d,rest}:
          Finite.Cell{
            bool_eq(Core.explicit_abstract_at(n,m,d),EffCore.row_abstract(n,Core.eff(n,m),d)),
            flags_eq_vec(p,n,m,rest)
          }

def get_flags_eq_vec(+k: Nat, +n: Nat, +m: Core.Core<n>,
    +ds: Finite.Vec(Index.At(n),k), +i: Index.At(k)) ->
    {Finite.get(Bool,k,flags_eq_vec(k,n,m,ds),i) ==
     bool_eq(Core.explicit_abstract_at(n,m,Finite.get(Index.At(n),k,ds,i)),
       EffCore.row_abstract(n,Core.eff(n,m),Finite.get(Index.At(n),k,ds,i))) : Bool}:
  match k:
    case 0n:
      Index.absurd(
        {Finite.get(Bool,0n,flags_eq_vec(0n,n,m,ds),i) ==
         bool_eq(Core.explicit_abstract_at(n,m,Finite.get(Index.At(n),0n,ds,i)),
           EffCore.row_abstract(n,Core.eff(n,m),Finite.get(Index.At(n),0n,ds,i))) : Bool},i)
    case 1n+p:
      match ds:
        case Finite.Cell{d,rest}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{j}: get_flags_eq_vec(p,n,m,rest,j)

def flags_match_bool(+n: Nat, +m: Core.Core<n>) -> Bool:
  EffCore.vec_all_true(n,flags_eq_vec(n,n,m,EffCore.indices_vec(n)))

def certify_flags_eq(+n: Nat, +m: Core.Core<n>,
    flags: @+d: Index.At(n) -> {Core.explicit_abstract_at(n,m,d) == EffCore.row_abstract(n,Core.eff(n,m),d) : Bool}) ->
    {flags_match_bool(n,m) == True{} : Bool}:
  +ivs: Finite.Vec(Index.At(n),n) = EffCore.indices_vec(n)
  EffCore.vec_certify_all(n,flags_eq_vec(n,n,m,ivs),i => hbad => (
    +d: Index.At(n) = Finite.get(Index.At(n),n,ivs,i)
    +hfalse: {bool_eq(Core.explicit_abstract_at(n,m,d),EffCore.row_abstract(n,Core.eff(n,m),d)) == False{} : Bool} =
      Equal.trans(Bool,
        bool_eq(Core.explicit_abstract_at(n,m,d),EffCore.row_abstract(n,Core.eff(n,m),d)),
        Finite.get(Bool,n,flags_eq_vec(n,n,m,ivs),i),False{},
        Equal.sym(Bool,Finite.get(Bool,n,flags_eq_vec(n,n,m,ivs),i),
          bool_eq(Core.explicit_abstract_at(n,m,d),EffCore.row_abstract(n,Core.eff(n,m),d)),
          get_flags_eq_vec(n,n,m,ivs,i)),
        hbad)
    Logic.false_true(Equal.trans(Bool,False{},
      bool_eq(Core.explicit_abstract_at(n,m,d),EffCore.row_abstract(n,Core.eff(n,m),d)),True{},
      Equal.sym(Bool,bool_eq(Core.explicit_abstract_at(n,m,d),EffCore.row_abstract(n,Core.eff(n,m),d)),False{},hfalse),
      bool_eq_complete(Core.explicit_abstract_at(n,m,d),EffCore.row_abstract(n,Core.eff(n,m),d),flags(d))))
  ))

def flags_eq_at(+n: Nat, +m: Core.Core<n>,
    +hok: {flags_match_bool(n,m) == True{} : Bool}, +d: Index.At(n)) ->
    {Core.explicit_abstract_at(n,m,d) == EffCore.row_abstract(n,Core.eff(n,m),d) : Bool}:
  +ivs: Finite.Vec(Index.At(n),n) = EffCore.indices_vec(n)
  +hget: {bool_eq(Core.explicit_abstract_at(n,m,Finite.get(Index.At(n),n,ivs,d)),
            EffCore.row_abstract(n,Core.eff(n,m),Finite.get(Index.At(n),n,ivs,d))) == True{} : Bool} =
    Equal.trans(Bool,
      bool_eq(Core.explicit_abstract_at(n,m,Finite.get(Index.At(n),n,ivs,d)),
        EffCore.row_abstract(n,Core.eff(n,m),Finite.get(Index.At(n),n,ivs,d))),
      Finite.get(Bool,n,flags_eq_vec(n,n,m,ivs),d),True{},
      Equal.sym(Bool,Finite.get(Bool,n,flags_eq_vec(n,n,m,ivs),d),
        bool_eq(Core.explicit_abstract_at(n,m,Finite.get(Index.At(n),n,ivs,d)),
          EffCore.row_abstract(n,Core.eff(n,m),Finite.get(Index.At(n),n,ivs,d))),
        get_flags_eq_vec(n,n,m,ivs,d)),
      EffCore.vec_all_at(n,flags_eq_vec(n,n,m,ivs),hok,d))
  +ht: {bool_eq(Core.explicit_abstract_at(n,m,d),EffCore.row_abstract(n,Core.eff(n,m),d)) == True{} : Bool} =
    Equal.trans(Bool,
      bool_eq(Core.explicit_abstract_at(n,m,d),EffCore.row_abstract(n,Core.eff(n,m),d)),
      bool_eq(Core.explicit_abstract_at(n,m,Finite.get(Index.At(n),n,ivs,d)),
        EffCore.row_abstract(n,Core.eff(n,m),Finite.get(Index.At(n),n,ivs,d))),
      True{},
      Equal.cong(Index.At(n),Bool,
        z => bool_eq(Core.explicit_abstract_at(n,m,z),EffCore.row_abstract(n,Core.eff(n,m),z)),
        d,Finite.get(Index.At(n),n,ivs,d),
        Equal.sym(Index.At(n),Finite.get(Index.At(n),n,ivs,d),d,EffCore.get_indices_vec(n,d))),
      hget)
  bool_eq_sound(Core.explicit_abstract_at(n,m,d),EffCore.row_abstract(n,Core.eff(n,m),d),ht)

# ============================================================================
# Section 2: Guarded Group Equivalence (direct_child_to/of + Range.transport)
# ============================================================================

def unwrap_group_range(-C: Data, -H: Data, -U: Data, -lookup: C -> Family.Row<C>,
    -p: C, -key: Fn.Code<H,U>,
    box: GroupSupport.GroupRangeBox<C,H,U,lookup,p,key>) ->
    Range.InRange(H,U,key,Defaults.group_range(Syntax.effective_group(Family.group(C,lookup(p))))):
  match box:
    case GroupSupport.GroupRangeBox{b}: b

def in_range_cast(-H: Data, -I: Data, +key: Fn.Code<H,I>,
    -r1: Builtin.Range, -r2: Builtin.Range,
    eq: {r1 == r2 : Builtin.Range},
    b: Range.InRange(H,I,key,r1)) -> Range.InRange(H,I,key,r2):
  %eq : Range.InRange(H,I,key,_)
  b

def child_objects_to_direct_code(+n: Nat, -U: Data, +e: EffCore.Core<n>,
    +s: Structural.Configuration<n,U>, +d: Index.At(n), +x: U) ->
    Iso.Code<
      GroupSupport.ChildObjectsFiber<n,U,EffCore.core_family(n,e),s,d,x>,
      Structural.ChildFiber<n,U,e,s,d,x>>:
  Iso.Code{w => cf =>
    {GroupSupport.child_objects_obj(n,U,EffCore.core_family(n,e),s,d,x,w) ==
     Structural.child_fiber_obj(n,U,e,s,d,x,cf) : U}}

def child_objects_to_direct_batch_step(+n: Nat, -U: Data, +e: EffCore.Core<n>,
    +s: Structural.Configuration<n,U>, +d: Index.At(n), +x: U, +q: Nat,
    +w: GroupSupport.ChildObjectsFiber<n,U,EffCore.core_family(n,e),s,d,x>,
    +wt: Finite.Vec(GroupSupport.ChildObjectsFiber<n,U,EffCore.core_family(n,e),s,d,x>,q),
    dc: GroupSemantics.DirectChild(n,U,e,s,d,x,
      GroupSupport.child_objects_obj(n,U,EffCore.core_family(n,e),s,d,x,w)),
    rec: Batch.ForwardAt(Unit,Unit,
      GroupSupport.ChildObjectsFiber<n,U,EffCore.core_family(n,e),s,d,x>,
      Structural.ChildFiber<n,U,e,s,d,x>,
      Embedding.point(GroupSupport.ChildObjectsFiber<n,U,EffCore.core_family(n,e),s,d,x>),
      Embedding.point(Structural.ChildFiber<n,U,e,s,d,x>),
      child_objects_to_direct_code(n,U,e,s,d,x),q,wt)) ->
    Batch.ForwardAt(Unit,Unit,
      GroupSupport.ChildObjectsFiber<n,U,EffCore.core_family(n,e),s,d,x>,
      Structural.ChildFiber<n,U,e,s,d,x>,
      Embedding.point(GroupSupport.ChildObjectsFiber<n,U,EffCore.core_family(n,e),s,d,x>),
      Embedding.point(Structural.ChildFiber<n,U,e,s,d,x>),
      child_objects_to_direct_code(n,U,e,s,d,x),1n+q,Finite.Cell{w,wt}):
  match dc:
    case (+cf,hcf):
      match rec:
        case (+ys,rels):
          (Finite.Cell{cf,ys},
           Finite.Cell{
             Iso.Rel{
               Iso.Witness{Equal.sym(U,
                 Structural.child_fiber_obj(n,U,e,s,d,x,cf),
                 GroupSupport.child_objects_obj(n,U,EffCore.core_family(n,e),s,d,x,w),
                 hcf)},
               Ends.Ends{{==},{==}}},
             rels})

def child_objects_to_direct_batch(+n: Nat, -U: Data, +e: EffCore.Core<n>,
    +sup: EffCore.Supported<n,e>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n), +x: U, +len: Nat,
    +ws: Finite.Vec(GroupSupport.ChildObjectsFiber<n,U,EffCore.core_family(n,e),s,d,x>,len)) ->
    Batch.ForwardAt(Unit,Unit,
      GroupSupport.ChildObjectsFiber<n,U,EffCore.core_family(n,e),s,d,x>,
      Structural.ChildFiber<n,U,e,s,d,x>,
      Embedding.point(GroupSupport.ChildObjectsFiber<n,U,EffCore.core_family(n,e),s,d,x>),
      Embedding.point(Structural.ChildFiber<n,U,e,s,d,x>),
      child_objects_to_direct_code(n,U,e,s,d,x),len,ws):
  match len:
    case 0n: (Unit{},Unit{})
    case 1n+q:
      match ws:
        case Finite.Cell{w,wt}:
          +w: GroupSupport.ChildObjectsFiber<n,U,EffCore.core_family(n,e),s,d,x> = w
          +y: U = GroupSupport.child_objects_obj(n,U,EffCore.core_family(n,e),s,d,x,w)
          child_objects_to_direct_batch_step(n,U,e,s,d,x,q,w,wt,
            GroupSemantics.direct_child_to(n,U,e,s,d,
              a => path => hne => c => hpar =>
                EffCore.supported_abstract_no_child(n,e,sup,a,
                  strict_ancestor_abstract(n,e,sup,d,a,path,hne),c,hpar),
              x,y,(w,{==})),
            child_objects_to_direct_batch(n,U,e,sup,s,d,x,q,wt))

def child_objects_to_direct_embedding(+n: Nat, -U: Data, +e: EffCore.Core<n>,
    +sup: EffCore.Supported<n,e>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n), +x: U) ->
    Embedding.Embedding<
      GroupSupport.ChildObjectsFiber<n,U,EffCore.core_family(n,e),s,d,x>,
      Structural.ChildFiber<n,U,e,s,d,x>,
      U,U,
      GroupSupport.child_objects_key(n,U,EffCore.core_family(n,e),s,d,x),
      Structural.child_fiber_key(n,U,e,s,d,x)>:
  Embedding.Embedding{
    child_objects_to_direct_code(n,U,e,s,d,x),
    len => ws => child_objects_to_direct_batch(n,U,e,sup,s,d,x,len,ws),
    x1 => x2 => y1 => y2 => same => r1 => r2 =>
      GroupSemantics.same_key_rel_out(
        GroupSupport.ChildObjectsFiber<n,U,EffCore.core_family(n,e),s,d,x>,
        Structural.ChildFiber<n,U,e,s,d,x>,
        U,
        GroupSupport.child_objects_key(n,U,EffCore.core_family(n,e),s,d,x),
        Structural.child_fiber_key(n,U,e,s,d,x),
        x1,x2,y1,y2,same,r1,r2),
    x1 => x2 => y1 => y2 => same => r1 => r2 =>
      GroupSemantics.same_key_rel_into(
        GroupSupport.ChildObjectsFiber<n,U,EffCore.core_family(n,e),s,d,x>,
        Structural.ChildFiber<n,U,e,s,d,x>,
        U,
        GroupSupport.child_objects_key(n,U,EffCore.core_family(n,e),s,d,x),
        Structural.child_fiber_key(n,U,e,s,d,x),
        x1,x2,y1,y2,same,r1,r2)
  }

def direct_to_child_objects_code(+n: Nat, -U: Data, +e: EffCore.Core<n>,
    +s: Structural.Configuration<n,U>, +d: Index.At(n), +x: U) ->
    Iso.Code<
      Structural.ChildFiber<n,U,e,s,d,x>,
      GroupSupport.ChildObjectsFiber<n,U,EffCore.core_family(n,e),s,d,x>>:
  Iso.Code{cf => w =>
    {Structural.child_fiber_obj(n,U,e,s,d,x,cf) ==
     GroupSupport.child_objects_obj(n,U,EffCore.core_family(n,e),s,d,x,w) : U}}

def direct_to_child_objects_batch_step(+n: Nat, -U: Data, +e: EffCore.Core<n>,
    +s: Structural.Configuration<n,U>, +d: Index.At(n), +x: U, +q: Nat,
    +cf: Structural.ChildFiber<n,U,e,s,d,x>,
    +cft: Finite.Vec(Structural.ChildFiber<n,U,e,s,d,x>,q),
    ch: GroupSupport.ChildObjects(n,U,EffCore.core_family(n,e),s,d,x,
      Structural.child_fiber_obj(n,U,e,s,d,x,cf)),
    rec: Batch.ForwardAt(Unit,Unit,
      Structural.ChildFiber<n,U,e,s,d,x>,
      GroupSupport.ChildObjectsFiber<n,U,EffCore.core_family(n,e),s,d,x>,
      Embedding.point(Structural.ChildFiber<n,U,e,s,d,x>),
      Embedding.point(GroupSupport.ChildObjectsFiber<n,U,EffCore.core_family(n,e),s,d,x>),
      direct_to_child_objects_code(n,U,e,s,d,x),q,cft)) ->
    Batch.ForwardAt(Unit,Unit,
      Structural.ChildFiber<n,U,e,s,d,x>,
      GroupSupport.ChildObjectsFiber<n,U,EffCore.core_family(n,e),s,d,x>,
      Embedding.point(Structural.ChildFiber<n,U,e,s,d,x>),
      Embedding.point(GroupSupport.ChildObjectsFiber<n,U,EffCore.core_family(n,e),s,d,x>),
      direct_to_child_objects_code(n,U,e,s,d,x),1n+q,Finite.Cell{cf,cft}):
  match ch:
    case (+w,hw):
      match rec:
        case (+ys,rels):
          (Finite.Cell{w,ys},
           Finite.Cell{
             Iso.Rel{
               Iso.Witness{Equal.sym(U,
                 GroupSupport.child_objects_obj(n,U,EffCore.core_family(n,e),s,d,x,w),
                 Structural.child_fiber_obj(n,U,e,s,d,x,cf),
                 hw)},
               Ends.Ends{{==},{==}}},
             rels})

def direct_to_child_objects_batch(+n: Nat, -U: Data, +e: EffCore.Core<n>,
    +s: Structural.Configuration<n,U>, +d: Index.At(n), +x: U, +len: Nat,
    +cfs: Finite.Vec(Structural.ChildFiber<n,U,e,s,d,x>,len)) ->
    Batch.ForwardAt(Unit,Unit,
      Structural.ChildFiber<n,U,e,s,d,x>,
      GroupSupport.ChildObjectsFiber<n,U,EffCore.core_family(n,e),s,d,x>,
      Embedding.point(Structural.ChildFiber<n,U,e,s,d,x>),
      Embedding.point(GroupSupport.ChildObjectsFiber<n,U,EffCore.core_family(n,e),s,d,x>),
      direct_to_child_objects_code(n,U,e,s,d,x),len,cfs):
  match len:
    case 0n: (Unit{},Unit{})
    case 1n+q:
      match cfs:
        case Finite.Cell{cf,cft}:
          +cf: Structural.ChildFiber<n,U,e,s,d,x> = cf
          +y: U = Structural.child_fiber_obj(n,U,e,s,d,x,cf)
          direct_to_child_objects_batch_step(n,U,e,s,d,x,q,cf,cft,
            GroupSemantics.direct_child_of(n,U,e,s,d,x,y,(cf,{==})),
            direct_to_child_objects_batch(n,U,e,s,d,x,q,cft))

def direct_to_child_objects_embedding(+n: Nat, -U: Data, +e: EffCore.Core<n>,
    +s: Structural.Configuration<n,U>, +d: Index.At(n), +x: U) ->
    Embedding.Embedding<
      Structural.ChildFiber<n,U,e,s,d,x>,
      GroupSupport.ChildObjectsFiber<n,U,EffCore.core_family(n,e),s,d,x>,
      U,U,
      Structural.child_fiber_key(n,U,e,s,d,x),
      GroupSupport.child_objects_key(n,U,EffCore.core_family(n,e),s,d,x)>:
  Embedding.Embedding{
    direct_to_child_objects_code(n,U,e,s,d,x),
    len => cfs => direct_to_child_objects_batch(n,U,e,s,d,x,len,cfs),
    x1 => x2 => y1 => y2 => same => r1 => r2 =>
      GroupSemantics.same_key_rel_out(
        Structural.ChildFiber<n,U,e,s,d,x>,
        GroupSupport.ChildObjectsFiber<n,U,EffCore.core_family(n,e),s,d,x>,
        U,
        Structural.child_fiber_key(n,U,e,s,d,x),
        GroupSupport.child_objects_key(n,U,EffCore.core_family(n,e),s,d,x),
        x1,x2,y1,y2,same,r1,r2),
    x1 => x2 => y1 => y2 => same => r1 => r2 =>
      GroupSemantics.same_key_rel_into(
        Structural.ChildFiber<n,U,e,s,d,x>,
        GroupSupport.ChildObjectsFiber<n,U,EffCore.core_family(n,e),s,d,x>,
        U,
        Structural.child_fiber_key(n,U,e,s,d,x),
        GroupSupport.child_objects_key(n,U,EffCore.core_family(n,e),s,d,x),
        x1,x2,y1,y2,same,r1,r2)
  }

# [proof->req~clafer-inherited-realization~1]
def guarded_groups_to(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +sup: EffCore.Supported<n,Core.eff(n,m)>,
    flags: @+d: Index.At(n) -> {Core.explicit_abstract_at(n,m,d) == EffCore.row_abstract(n,Core.eff(n,m),d) : Bool},
    bounds: @+d: Index.At(n) ->
      {EffCore.group_at(n,Core.eff(n,m),d) ==
       Defaults.group_range(Syntax.effective_group(Family.group(Index.At(n),EffCore.row_at(n,Core.eff(n,m),d)))) :
       Builtin.Range},
    grps: Core.Groups(n,U,m,s)) ->
    Structural.Groups(n,U,Core.eff(n,m),s):
  +e: EffCore.Core<n> = Core.eff(n,m)
  d => hra => x => hx => (
    +hea: {Core.explicit_abstract_at(n,m,d) == False{} : Bool} =
      Equal.trans(Bool,Core.explicit_abstract_at(n,m,d),EffCore.row_abstract(n,e,d),False{},flags(d),hra)
    +fam_r: Builtin.Range =
      Defaults.group_range(Syntax.effective_group(Family.group(Index.At(n),EffCore.row_at(n,e,d))))
    in_range_cast(
      Structural.ChildFiber<n,U,e,s,d,x>,U,Structural.child_fiber_key(n,U,e,s,d,x),
      fam_r,EffCore.group_at(n,e,d),
      Equal.sym(Builtin.Range,EffCore.group_at(n,e,d),fam_r,bounds(d)),
      Range.transport(
        GroupSupport.ChildObjectsFiber<n,U,EffCore.core_family(n,e),s,d,x>,
        Structural.ChildFiber<n,U,e,s,d,x>,U,U,
        GroupSupport.child_objects_key(n,U,EffCore.core_family(n,e),s,d,x),
        Structural.child_fiber_key(n,U,e,s,d,x),
        fam_r,
        child_objects_to_direct_embedding(n,U,e,sup,s,d,x),
        direct_to_child_objects_embedding(n,U,e,s,d,x),
        unwrap_group_range(Index.At(n),
          GroupSupport.ChildObjectsFiber<n,U,EffCore.core_family(n,e),s,d,x>,
          U,EffCore.row_fn(n,e),d,
          GroupSupport.child_objects_key(n,U,EffCore.core_family(n,e),s,d,x),
          grps(d,hea,x,hx))))
  )

# [proof->req~clafer-inherited-realization~1]
def guarded_groups_of(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +sup: EffCore.Supported<n,Core.eff(n,m)>,
    flags: @+d: Index.At(n) -> {Core.explicit_abstract_at(n,m,d) == EffCore.row_abstract(n,Core.eff(n,m),d) : Bool},
    bounds: @+d: Index.At(n) ->
      {EffCore.group_at(n,Core.eff(n,m),d) ==
       Defaults.group_range(Syntax.effective_group(Family.group(Index.At(n),EffCore.row_at(n,Core.eff(n,m),d)))) :
       Builtin.Range},
    grps: Structural.Groups(n,U,Core.eff(n,m),s)) ->
    Core.Groups(n,U,m,s):
  +e: EffCore.Core<n> = Core.eff(n,m)
  d => hea => x => hx => (
    +hra: {EffCore.row_abstract(n,e,d) == False{} : Bool} =
      Equal.trans(Bool,EffCore.row_abstract(n,e,d),Core.explicit_abstract_at(n,m,d),False{},
        Equal.sym(Bool,Core.explicit_abstract_at(n,m,d),EffCore.row_abstract(n,e,d),flags(d)),hea)
    +fam_r: Builtin.Range =
      Defaults.group_range(Syntax.effective_group(Family.group(Index.At(n),EffCore.row_at(n,e,d))))
    GroupSupport.GroupRangeBox{
      Range.transport(
        Structural.ChildFiber<n,U,e,s,d,x>,
        GroupSupport.ChildObjectsFiber<n,U,EffCore.core_family(n,e),s,d,x>,U,U,
        Structural.child_fiber_key(n,U,e,s,d,x),
        GroupSupport.child_objects_key(n,U,EffCore.core_family(n,e),s,d,x),
        fam_r,
        direct_to_child_objects_embedding(n,U,e,s,d,x),
        child_objects_to_direct_embedding(n,U,e,sup,s,d,x),
        in_range_cast(
          Structural.ChildFiber<n,U,e,s,d,x>,U,Structural.child_fiber_key(n,U,e,s,d,x),
          EffCore.group_at(n,e,d),fam_r,bounds(d),
          grps(d,hra,x,hx)))
    }
  )

# ============================================================================
# Section 3: Guarded Compatibility & Supported AST Projection Compatibility
# ============================================================================

def guarded_abstracts_to(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    flags: @+d: Index.At(n) -> {Core.explicit_abstract_at(n,m,d) == EffCore.row_abstract(n,Core.eff(n,m),d) : Bool},
    abs: Core.Abstracts(n,U,m,s)) -> Structural.Abstracts(n,U,Core.eff(n,m),s):
  d => hra =>
    abs(d,Equal.trans(Bool,Core.explicit_abstract_at(n,m,d),EffCore.row_abstract(n,Core.eff(n,m),d),True{},flags(d),hra))

def guarded_abstracts_of(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    flags: @+d: Index.At(n) -> {Core.explicit_abstract_at(n,m,d) == EffCore.row_abstract(n,Core.eff(n,m),d) : Bool},
    abs: Structural.Abstracts(n,U,Core.eff(n,m),s)) -> Core.Abstracts(n,U,m,s):
  d => hea =>
    abs(d,Equal.trans(Bool,EffCore.row_abstract(n,Core.eff(n,m),d),Core.explicit_abstract_at(n,m,d),True{},
      Equal.sym(Bool,Core.explicit_abstract_at(n,m,d),EffCore.row_abstract(n,Core.eff(n,m),d),flags(d)),hea))

# [proof->req~clafer-inherited-realization~1]
def guarded_compatibility_to(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +sup: EffCore.Supported<n,Core.eff(n,m)>,
    flags: @+d: Index.At(n) -> {Core.explicit_abstract_at(n,m,d) == EffCore.row_abstract(n,Core.eff(n,m),d) : Bool},
    bounds: @+d: Index.At(n) ->
      {EffCore.group_at(n,Core.eff(n,m),d) ==
       Defaults.group_range(Syntax.effective_group(Family.group(Index.At(n),EffCore.row_at(n,Core.eff(n,m),d)))) :
       Builtin.Range},
    sat: Core.Satisfies<n,U,m,s>) ->
    Structural.StructuralSatisfies<n,U,Core.eff(n,m),s>:
  match sat:
    case Core.Satisfies{typed,rooted,loc,abs,grps,dd}:
      +hflags: {flags_match_bool(n,m) == True{} : Bool} = certify_flags_eq(n,m,flags)
      Bridge.structural_split_of(n,U,Core.eff(n,m),s,typed,
        (rooted,
         (guarded_abstracts_to(n,U,m,s,d => flags_eq_at(n,m,hflags,d),abs),
          (guarded_groups_to(n,U,m,s,sup,d => flags_eq_at(n,m,hflags,d),bounds,grps),
           dd))),
        loc)

def guarded_compatibility_of_split(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +sup: EffCore.Supported<n,Core.eff(n,m)>,
    +hflags: {flags_match_bool(n,m) == True{} : Bool},
    bounds: @+d: Index.At(n) ->
      {EffCore.group_at(n,Core.eff(n,m),d) ==
       Defaults.group_range(Syntax.effective_group(Family.group(Index.At(n),EffCore.row_at(n,Core.eff(n,m),d)))) :
       Builtin.Range},
    split: Structural.Typed(n,U,Core.eff(n,m),s) &
      (Bridge.GlobalConditions(n,U,Core.eff(n,m),s) & Bridge.LocalConditions(n,U,Core.eff(n,m),s))) ->
    Core.Satisfies<n,U,m,s>:
  match split:
    case (typed,((rooted,(abs,(grps,dd))),loc)):
      Core.Satisfies{
        typed,rooted,loc,
        guarded_abstracts_of(n,U,m,s,d => flags_eq_at(n,m,hflags,d),abs),
        guarded_groups_of(n,U,m,s,sup,d => flags_eq_at(n,m,hflags,d),bounds,grps),
        dd
      }

# [proof->req~clafer-inherited-realization~1]
def guarded_compatibility_of(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +sup: EffCore.Supported<n,Core.eff(n,m)>,
    flags: @+d: Index.At(n) -> {Core.explicit_abstract_at(n,m,d) == EffCore.row_abstract(n,Core.eff(n,m),d) : Bool},
    bounds: @+d: Index.At(n) ->
      {EffCore.group_at(n,Core.eff(n,m),d) ==
       Defaults.group_range(Syntax.effective_group(Family.group(Index.At(n),EffCore.row_at(n,Core.eff(n,m),d)))) :
       Builtin.Range},
    sat: Structural.StructuralSatisfies<n,U,Core.eff(n,m),s>) ->
    Core.Satisfies<n,U,m,s>:
  +hflags: {flags_match_bool(n,m) == True{} : Bool} = certify_flags_eq(n,m,flags)
  guarded_compatibility_of_split(n,U,m,s,sup,hflags,bounds,
    Bridge.structural_split_to(n,U,Core.eff(n,m),s,sat))

def of_ast_bounds(+ast: Traversal.AST, +rf: Occurrence.At(ast), +d: Occurrence.At(ast)) ->
    {EffCore.group_at(EffCore.entry_count(ast),EffCore.erase_code(ast,rf),d) ==
     Defaults.group_range(Syntax.effective_group(Family.group(Occurrence.At(ast),
       EffCore.row_at(EffCore.entry_count(ast),EffCore.erase_code(ast,rf),d)))) : Builtin.Range}:
  +n: Nat = EffCore.entry_count(ast)
  +e: EffCore.Core<n> = EffCore.erase_code(ast,rf)
  Equal.trans(Builtin.Range,
    EffCore.group_at(n,e,d),
    EffCore.erase_group_at(ast,d),
    Defaults.group_range(Syntax.effective_group(Family.group(Occurrence.At(ast),EffCore.row_at(n,e,d)))),
    EffCore.erase_group_eq(ast,rf,d),
    Equal.cong(Family.Row<Occurrence.At(ast)>,Builtin.Range,
      row => Defaults.group_range(Syntax.effective_group(Family.group(Occurrence.At(ast),row))),
      CompileFamily.row_at(ast,d),EffCore.row_at(n,e,d),
      Equal.sym(Family.Row<Occurrence.At(ast)>,EffCore.row_at(n,e,d),CompileFamily.row_at(ast,d),
        EffCore.erase_row_eq(ast,rf,d))))

# [proof->req~clafer-inherited-realization~1]
def supported_input_compatibility_to(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<EffCore.entry_count(ast),U>,
    selected: Core.Selected(EffCore.entry_count(ast),Core.of_ast(ast,rf)),
    +sup: EffCore.Supported<EffCore.entry_count(ast),EffCore.erase_code(ast,rf)>,
    sat: Core.Satisfies<EffCore.entry_count(ast),U,Core.of_ast(ast,rf),s>) ->
    Structural.StructuralSatisfies<EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s>:
  +n: Nat = EffCore.entry_count(ast)
  +m: Core.Core<n> = Core.of_ast(ast,rf)
  guarded_compatibility_to(n,U,m,s,sup,
    d => guarded_flags(n,m,selected,sup,d),
    d => of_ast_bounds(ast,rf,d),
    sat)

# [proof->req~clafer-inherited-realization~1]
def supported_input_compatibility_of(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<EffCore.entry_count(ast),U>,
    selected: Core.Selected(EffCore.entry_count(ast),Core.of_ast(ast,rf)),
    +sup: EffCore.Supported<EffCore.entry_count(ast),EffCore.erase_code(ast,rf)>,
    sat: Structural.StructuralSatisfies<EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s>) ->
    Core.Satisfies<EffCore.entry_count(ast),U,Core.of_ast(ast,rf),s>:
  +n: Nat = EffCore.entry_count(ast)
  +m: Core.Core<n> = Core.of_ast(ast,rf)
  guarded_compatibility_of(n,U,m,s,sup,
    d => guarded_flags(n,m,selected,sup,d),
    d => of_ast_bounds(ast,rf,d),
    sat)
