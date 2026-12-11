import Base
import ./Candidate.bend as Candidate
import ./Count.bend as Count
import ./Checker.bend as Checker
import ../structural_semantics/Core.bend as Core
import ../structural_semantics/Structural.bend as Structural
import ../inherited_realization/Core.bend as InhCore
import ../inherited_realization/Compatibility.bend as InhCompat
import ../compile_structure/Lookup.bend as Lookup
import ../compile_structure/DecideWF.bend as DecideWF
import ../syntax/Data.bend as Syntax
import ../syntax/Traversal.bend as Traversal
import ../validity/Occurrence.bend as Occurrence
import ../mcs_family/Reference.bend as FamilyRef
import ../../FormalCD/canonical_restrictions/Choice.bend as Choice
import ../../DPGraph/multiplicity/Finite.bend as Finite
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/signature/Index.bend as Index

# SoSyM §6.1–6.2; Clafer.Verification.Finite (checks_iff, check_correct,
# malformed_rejected), ImportMain (failedPredicates), and
# Clafer.Semantics.RealizationCompatibility (supported_checker_compatibility):
# Soundness and completeness of Checker.check_occ against StructuralSatisfies,
# malformed-candidate rejection, diagnostic tag agreement, and guarded
# inherited-realization compatibility. All proofs target Checker.check_occ so
# single-site mutation of Checker.check leaves this proof module valid.

# ============================================================================
# Section 1: Boolean & Stratified Quantifier Reflection Helpers
# ============================================================================

def false_absurd(+b: Bool, hf: {b == False{} : Bool}, ht: {b == True{} : Bool}) -> Empty:
  Logic.false_true(Equal.trans(Bool,False{},b,True{},Equal.sym(Bool,b,False{},hf),ht))

def bool_eq_false_of_not_true(+b: Bool, +val: Bool, hval: {b == val : Bool},
    nt: {b == True{} : Bool} -> Empty) -> {b == False{} : Bool}:
  match val:
    case False{}: hval
    case True{}: Index.absurd({b == False{} : Bool},nt(hval))

def imp_complete(+a: Bool, -b: Bool,
    prove_b: @+ha: {a == True{} : Bool} -> {b == True{} : Bool}) ->
    {DecideWF.imp_bool(a,b) == True{} : Bool}:
  match a:
    case False{}: {==}
    case True{}: prove_b({==})

def not_complete(+b: Bool, ref: @+ht: {b == True{} : Bool} -> Empty) -> {Bool.not(b) == True{} : Bool}:
  match b:
    case False{}: {==}
    case True{}: Index.absurd({False{} == True{} : Bool},ref({==}))

def not_sound(+b: Bool, hnot: {Bool.not(b) == True{} : Bool}, ht: {b == True{} : Bool}) -> Empty:
  false_absurd(b,Core.not_true_to_false(b,hnot),ht)

def or_split(+a: Bool, -b: Bool, h: {Bool.or(a,b) == True{} : Bool}) ->
    Either<&2,&2,{a == True{} : Bool},{b == True{} : Bool}>:
  match a:
    case True{}: Inl{{==}}
    case False{}: Inr{h}

def idx_neq_not_eq(+k: Nat, +a: Index.At(k), +b: Index.At(k),
    hne: {a == b : Index.At(k)} -> Empty) -> {Bool.not(Core.idx_eq(k,a,b)) == True{} : Bool}:
  not_complete(Core.idx_eq(k,a,b),h => hne(Core.idx_eq_sound(k,a,b,h)))

def not_idx_eq_neq(+k: Nat, +a: Index.At(k), +b: Index.At(k),
    hnot: {Bool.not(Core.idx_eq(k,a,b)) == True{} : Bool},
    heq: {a == b : Index.At(k)}) -> Empty:
  not_sound(Core.idx_eq(k,a,b),hnot,Core.idx_eq_complete(k,a,b,heq))

def opt_head_sound(+n: Nat, +size: Nat, +c: Candidate.Candidate<n,size>,
    +o: Maybe<&2,Index.At(n)>, +x: Index.At(size),
    h: {Checker.opt_head_bit(n,size,c,o,x) == True{} : Bool}) ->
    (&d: Index.At(n) ->
      ({o == Some{d} : Maybe<&2,Index.At(n)>} &
       Structural.InHead(n,Index.At(size),Candidate.realize(n,size,c),d,x))):
  match o:
    case None{}:
      Index.absurd(
        &d: Index.At(n) ->
          ({None{} == Some{d} : Maybe<&2,Index.At(n)>} &
           Structural.InHead(n,Index.At(size),Candidate.realize(n,size,c),d,x)),
        Logic.false_true(h))
    case Some{d}:
      (d,({==},Candidate.in_head_of(n,size,c,d,x,h)))

def opt_head_complete(+n: Nat, +size: Nat, +c: Candidate.Candidate<n,size>,
    +o: Maybe<&2,Index.At(n)>, +d: Index.At(n), +x: Index.At(size),
    ho: {o == Some{d} : Maybe<&2,Index.At(n)>},
    hx: Structural.InHead(n,Index.At(size),Candidate.realize(n,size,c),d,x)) ->
    {Checker.opt_head_bit(n,size,c,o,x) == True{} : Bool}:
  Equal.trans(Bool,
    Checker.opt_head_bit(n,size,c,o,x),
    Candidate.head_bit(n,size,c,d,x),True{},
    Equal.cong(Maybe<&2,Index.At(n)>,Bool,z => Checker.opt_head_bit(n,size,c,z,x),o,Some{d},ho),
    Candidate.in_head_to(n,size,c,d,x,hx))

# Level 0 Decl reflection
def get_vec_q0_decl(+k: Nat, +n: Nat, +size: Nat, +m: Core.Core<n>,
    +c: Candidate.Candidate<n,size>, +q: Checker.Q0Decl<n,size>,
    +ds: Finite.Vec(Index.At(n),k), +i: Index.At(k)) ->
    {Finite.get(Bool,k,Checker.vec_q0_decl(k,n,size,m,c,q,ds),i) ==
     Checker.eval_q0_decl(n,size,m,c,q,Finite.get(Index.At(n),k,ds,i)) : Bool}:
  match k:
    case 0n:
      Index.absurd(
        {Finite.get(Bool,0n,Checker.vec_q0_decl(0n,n,size,m,c,q,ds),i) ==
         Checker.eval_q0_decl(n,size,m,c,q,Finite.get(Index.At(n),0n,ds,i)) : Bool},i)
    case 1n+p:
      match ds:
        case Finite.Cell{d,dt}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{j}: get_vec_q0_decl(p,n,size,m,c,q,dt,j)

def all_q0_decl_at(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +q: Checker.Q0Decl<n,size>,
    +hok: {Checker.all_q0_decl(n,size,m,c,q) == True{} : Bool}, +d: Index.At(n)) ->
    {Checker.eval_q0_decl(n,size,m,c,q,d) == True{} : Bool}:
  +ds: Finite.Vec(Index.At(n),n) = Core.indices_vec(n)
  +hg: {Checker.eval_q0_decl(n,size,m,c,q,Finite.get(Index.At(n),n,ds,d)) == True{} : Bool} =
    Equal.trans(Bool,
      Checker.eval_q0_decl(n,size,m,c,q,Finite.get(Index.At(n),n,ds,d)),
      Finite.get(Bool,n,Checker.vec_q0_decl(n,n,size,m,c,q,ds),d),True{},
      Equal.sym(Bool,Finite.get(Bool,n,Checker.vec_q0_decl(n,n,size,m,c,q,ds),d),
        Checker.eval_q0_decl(n,size,m,c,q,Finite.get(Index.At(n),n,ds,d)),
        get_vec_q0_decl(n,n,size,m,c,q,ds,d)),
      Core.vec_all_at(n,Checker.vec_q0_decl(n,n,size,m,c,q,ds),hok,d))
  Equal.trans(Bool,
    Checker.eval_q0_decl(n,size,m,c,q,d),
    Checker.eval_q0_decl(n,size,m,c,q,Finite.get(Index.At(n),n,ds,d)),True{},
    Equal.cong(Index.At(n),Bool,z => Checker.eval_q0_decl(n,size,m,c,q,z),
      d,Finite.get(Index.At(n),n,ds,d),
      Equal.sym(Index.At(n),Finite.get(Index.At(n),n,ds,d),d,Core.get_indices_vec(n,d))),
    hg)

def all_q0_decl_certify(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +q: Checker.Q0Decl<n,size>,
    prove: @+d: Index.At(n) -> {Checker.eval_q0_decl(n,size,m,c,q,d) == True{} : Bool}) ->
    {Checker.all_q0_decl(n,size,m,c,q) == True{} : Bool}:
  +ds: Finite.Vec(Index.At(n),n) = Core.indices_vec(n)
  Core.vec_certify_all(n,Checker.vec_q0_decl(n,n,size,m,c,q,ds),i => hbad => (
    +d: Index.At(n) = Finite.get(Index.At(n),n,ds,i)
    false_absurd(Checker.eval_q0_decl(n,size,m,c,q,d),
      Equal.trans(Bool,Checker.eval_q0_decl(n,size,m,c,q,d),
        Finite.get(Bool,n,Checker.vec_q0_decl(n,n,size,m,c,q,ds),i),False{},
        Equal.sym(Bool,Finite.get(Bool,n,Checker.vec_q0_decl(n,n,size,m,c,q,ds),i),
          Checker.eval_q0_decl(n,size,m,c,q,d),get_vec_q0_decl(n,n,size,m,c,q,ds,i)),
        hbad),
      prove(d))
  ))

type Q0DeclWit<-n: Nat, -size: Nat, -m: Core.Core<n>, -c: Candidate.Candidate<n,size>,
    -q: Checker.Q0Decl<n,size>> is Data:
  Q0DeclWit{
    +idx: Index.At(n),
    +ok: {Checker.eval_q0_decl(n,size,m,c,q,idx) == True{} : Bool}
  }

def any_q0_decl_witness_use(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +q: Checker.Q0Decl<n,size>,
    wit: Core.VecGood<n,Checker.vec_q0_decl(n,n,size,m,c,q,Core.indices_vec(n))>) ->
    Q0DeclWit<n,size,m,c,q>:
  match wit:
    case Core.VecGood{i,hi}:
      +i: Index.At(n) = i
      +ds: Finite.Vec(Index.At(n),n) = Core.indices_vec(n)
      +d: Index.At(n) = Finite.get(Index.At(n),n,ds,i)
      Q0DeclWit{d,
        Equal.trans(Bool,Checker.eval_q0_decl(n,size,m,c,q,d),
          Finite.get(Bool,n,Checker.vec_q0_decl(n,n,size,m,c,q,ds),i),True{},
          Equal.sym(Bool,Finite.get(Bool,n,Checker.vec_q0_decl(n,n,size,m,c,q,ds),i),
            Checker.eval_q0_decl(n,size,m,c,q,d),get_vec_q0_decl(n,n,size,m,c,q,ds,i)),
          hi)}

def any_q0_decl_witness(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +q: Checker.Q0Decl<n,size>,
    +hok: {Checker.any_q0_decl(n,size,m,c,q) == True{} : Bool}) ->
    Q0DeclWit<n,size,m,c,q>:
  any_q0_decl_witness_use(n,size,m,c,q,
    Core.vec_any_witness(n,Checker.vec_q0_decl(n,n,size,m,c,q,Core.indices_vec(n)),hok))

def any_q0_decl_complete(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +q: Checker.Q0Decl<n,size>, +d: Index.At(n),
    +hd: {Checker.eval_q0_decl(n,size,m,c,q,d) == True{} : Bool}) ->
    {Checker.any_q0_decl(n,size,m,c,q) == True{} : Bool}:
  +ds: Finite.Vec(Index.At(n),n) = Core.indices_vec(n)
  +hc: {Finite.get(Bool,n,Checker.vec_q0_decl(n,n,size,m,c,q,ds),d) == True{} : Bool} =
    Equal.trans(Bool,
      Finite.get(Bool,n,Checker.vec_q0_decl(n,n,size,m,c,q,ds),d),
      Checker.eval_q0_decl(n,size,m,c,q,Finite.get(Index.At(n),n,ds,d)),True{},
      get_vec_q0_decl(n,n,size,m,c,q,ds,d),
      Equal.trans(Bool,
        Checker.eval_q0_decl(n,size,m,c,q,Finite.get(Index.At(n),n,ds,d)),
        Checker.eval_q0_decl(n,size,m,c,q,d),True{},
        Equal.cong(Index.At(n),Bool,z => Checker.eval_q0_decl(n,size,m,c,q,z),
          Finite.get(Index.At(n),n,ds,d),d,Core.get_indices_vec(n,d)),
        hd))
  Core.vec_any_complete(n,Checker.vec_q0_decl(n,n,size,m,c,q,ds),d,hc)

# Level 0 Obj reflection
def get_vec_q0_obj(+k: Nat, +n: Nat, +size: Nat, +m: Core.Core<n>,
    +c: Candidate.Candidate<n,size>, +q: Checker.Q0Obj<n,size>,
    +js: Finite.Vec(Index.At(size),k), +i: Index.At(k)) ->
    {Finite.get(Bool,k,Checker.vec_q0_obj(k,n,size,m,c,q,js),i) ==
     Checker.eval_q0_obj(n,size,m,c,q,Finite.get(Index.At(size),k,js,i)) : Bool}:
  match k:
    case 0n:
      Index.absurd(
        {Finite.get(Bool,0n,Checker.vec_q0_obj(0n,n,size,m,c,q,js),i) ==
         Checker.eval_q0_obj(n,size,m,c,q,Finite.get(Index.At(size),0n,js,i)) : Bool},i)
    case 1n+p:
      match js:
        case Finite.Cell{j,jt}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{i2}: get_vec_q0_obj(p,n,size,m,c,q,jt,i2)

def all_q0_obj_at(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +q: Checker.Q0Obj<n,size>,
    +hok: {Checker.all_q0_obj(n,size,m,c,q) == True{} : Bool}, +x: Index.At(size)) ->
    {Checker.eval_q0_obj(n,size,m,c,q,x) == True{} : Bool}:
  +xs: Finite.Vec(Index.At(size),size) = Core.indices_vec(size)
  +hg: {Checker.eval_q0_obj(n,size,m,c,q,Finite.get(Index.At(size),size,xs,x)) == True{} : Bool} =
    Equal.trans(Bool,
      Checker.eval_q0_obj(n,size,m,c,q,Finite.get(Index.At(size),size,xs,x)),
      Finite.get(Bool,size,Checker.vec_q0_obj(size,n,size,m,c,q,xs),x),True{},
      Equal.sym(Bool,Finite.get(Bool,size,Checker.vec_q0_obj(size,n,size,m,c,q,xs),x),
        Checker.eval_q0_obj(n,size,m,c,q,Finite.get(Index.At(size),size,xs,x)),
        get_vec_q0_obj(size,n,size,m,c,q,xs,x)),
      Core.vec_all_at(size,Checker.vec_q0_obj(size,n,size,m,c,q,xs),hok,x))
  Equal.trans(Bool,
    Checker.eval_q0_obj(n,size,m,c,q,x),
    Checker.eval_q0_obj(n,size,m,c,q,Finite.get(Index.At(size),size,xs,x)),True{},
    Equal.cong(Index.At(size),Bool,z => Checker.eval_q0_obj(n,size,m,c,q,z),
      x,Finite.get(Index.At(size),size,xs,x),
      Equal.sym(Index.At(size),Finite.get(Index.At(size),size,xs,x),x,Core.get_indices_vec(size,x))),
    hg)

def all_q0_obj_certify(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +q: Checker.Q0Obj<n,size>,
    prove: @+x: Index.At(size) -> {Checker.eval_q0_obj(n,size,m,c,q,x) == True{} : Bool}) ->
    {Checker.all_q0_obj(n,size,m,c,q) == True{} : Bool}:
  +xs: Finite.Vec(Index.At(size),size) = Core.indices_vec(size)
  Core.vec_certify_all(size,Checker.vec_q0_obj(size,n,size,m,c,q,xs),i => hbad => (
    +x: Index.At(size) = Finite.get(Index.At(size),size,xs,i)
    false_absurd(Checker.eval_q0_obj(n,size,m,c,q,x),
      Equal.trans(Bool,Checker.eval_q0_obj(n,size,m,c,q,x),
        Finite.get(Bool,size,Checker.vec_q0_obj(size,n,size,m,c,q,xs),i),False{},
        Equal.sym(Bool,Finite.get(Bool,size,Checker.vec_q0_obj(size,n,size,m,c,q,xs),i),
          Checker.eval_q0_obj(n,size,m,c,q,x),get_vec_q0_obj(size,n,size,m,c,q,xs,i)),
        hbad),
      prove(x))
  ))

type Q0ObjWit<-n: Nat, -size: Nat, -m: Core.Core<n>, -c: Candidate.Candidate<n,size>,
    -q: Checker.Q0Obj<n,size>> is Data:
  Q0ObjWit{
    +idx: Index.At(size),
    +ok: {Checker.eval_q0_obj(n,size,m,c,q,idx) == True{} : Bool}
  }

def any_q0_obj_witness_use(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +q: Checker.Q0Obj<n,size>,
    wit: Core.VecGood<size,Checker.vec_q0_obj(size,n,size,m,c,q,Core.indices_vec(size))>) ->
    Q0ObjWit<n,size,m,c,q>:
  match wit:
    case Core.VecGood{i,hi}:
      +i: Index.At(size) = i
      +xs: Finite.Vec(Index.At(size),size) = Core.indices_vec(size)
      +x: Index.At(size) = Finite.get(Index.At(size),size,xs,i)
      Q0ObjWit{x,
        Equal.trans(Bool,Checker.eval_q0_obj(n,size,m,c,q,x),
          Finite.get(Bool,size,Checker.vec_q0_obj(size,n,size,m,c,q,xs),i),True{},
          Equal.sym(Bool,Finite.get(Bool,size,Checker.vec_q0_obj(size,n,size,m,c,q,xs),i),
            Checker.eval_q0_obj(n,size,m,c,q,x),get_vec_q0_obj(size,n,size,m,c,q,xs,i)),
          hi)}

def any_q0_obj_witness(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +q: Checker.Q0Obj<n,size>,
    +hok: {Checker.any_q0_obj(n,size,m,c,q) == True{} : Bool}) ->
    Q0ObjWit<n,size,m,c,q>:
  any_q0_obj_witness_use(n,size,m,c,q,
    Core.vec_any_witness(size,Checker.vec_q0_obj(size,n,size,m,c,q,Core.indices_vec(size)),hok))

def any_q0_obj_complete(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +q: Checker.Q0Obj<n,size>, +x: Index.At(size),
    +hx: {Checker.eval_q0_obj(n,size,m,c,q,x) == True{} : Bool}) ->
    {Checker.any_q0_obj(n,size,m,c,q) == True{} : Bool}:
  +xs: Finite.Vec(Index.At(size),size) = Core.indices_vec(size)
  +hc: {Finite.get(Bool,size,Checker.vec_q0_obj(size,n,size,m,c,q,xs),x) == True{} : Bool} =
    Equal.trans(Bool,
      Finite.get(Bool,size,Checker.vec_q0_obj(size,n,size,m,c,q,xs),x),
      Checker.eval_q0_obj(n,size,m,c,q,Finite.get(Index.At(size),size,xs,x)),True{},
      get_vec_q0_obj(size,n,size,m,c,q,xs,x),
      Equal.trans(Bool,
        Checker.eval_q0_obj(n,size,m,c,q,Finite.get(Index.At(size),size,xs,x)),
        Checker.eval_q0_obj(n,size,m,c,q,x),True{},
        Equal.cong(Index.At(size),Bool,z => Checker.eval_q0_obj(n,size,m,c,q,z),
          Finite.get(Index.At(size),size,xs,x),x,Core.get_indices_vec(size,x)),
        hx))
  Core.vec_any_complete(size,Checker.vec_q0_obj(size,n,size,m,c,q,xs),x,hc)

def any_q0_obj_false_at(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +q: Checker.Q0Obj<n,size>,
    +hf: {Checker.any_q0_obj(n,size,m,c,q) == False{} : Bool},
    +x: Index.At(size), +hx: {Checker.eval_q0_obj(n,size,m,c,q,x) == True{} : Bool}) -> Empty:
  false_absurd(Checker.any_q0_obj(n,size,m,c,q),hf,any_q0_obj_complete(n,size,m,c,q,x,hx))

# Level 1 Decl reflection
def get_vec_q1_decl(+k: Nat, +n: Nat, +size: Nat, +m: Core.Core<n>,
    +c: Candidate.Candidate<n,size>, +q: Checker.Q1Decl<n,size>,
    +ds: Finite.Vec(Index.At(n),k), +i: Index.At(k)) ->
    {Finite.get(Bool,k,Checker.vec_q1_decl(k,n,size,m,c,q,ds),i) ==
     Checker.eval_q1_decl(n,size,m,c,q,Finite.get(Index.At(n),k,ds,i)) : Bool}:
  match k:
    case 0n:
      Index.absurd(
        {Finite.get(Bool,0n,Checker.vec_q1_decl(0n,n,size,m,c,q,ds),i) ==
         Checker.eval_q1_decl(n,size,m,c,q,Finite.get(Index.At(n),0n,ds,i)) : Bool},i)
    case 1n+p:
      match ds:
        case Finite.Cell{d,dt}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{j}: get_vec_q1_decl(p,n,size,m,c,q,dt,j)

def all_q1_decl_at(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +q: Checker.Q1Decl<n,size>,
    +hok: {Checker.all_q1_decl(n,size,m,c,q) == True{} : Bool}, +d: Index.At(n)) ->
    {Checker.eval_q1_decl(n,size,m,c,q,d) == True{} : Bool}:
  +ds: Finite.Vec(Index.At(n),n) = Core.indices_vec(n)
  +hg: {Checker.eval_q1_decl(n,size,m,c,q,Finite.get(Index.At(n),n,ds,d)) == True{} : Bool} =
    Equal.trans(Bool,
      Checker.eval_q1_decl(n,size,m,c,q,Finite.get(Index.At(n),n,ds,d)),
      Finite.get(Bool,n,Checker.vec_q1_decl(n,n,size,m,c,q,ds),d),True{},
      Equal.sym(Bool,Finite.get(Bool,n,Checker.vec_q1_decl(n,n,size,m,c,q,ds),d),
        Checker.eval_q1_decl(n,size,m,c,q,Finite.get(Index.At(n),n,ds,d)),
        get_vec_q1_decl(n,n,size,m,c,q,ds,d)),
      Core.vec_all_at(n,Checker.vec_q1_decl(n,n,size,m,c,q,ds),hok,d))
  Equal.trans(Bool,
    Checker.eval_q1_decl(n,size,m,c,q,d),
    Checker.eval_q1_decl(n,size,m,c,q,Finite.get(Index.At(n),n,ds,d)),True{},
    Equal.cong(Index.At(n),Bool,z => Checker.eval_q1_decl(n,size,m,c,q,z),
      d,Finite.get(Index.At(n),n,ds,d),
      Equal.sym(Index.At(n),Finite.get(Index.At(n),n,ds,d),d,Core.get_indices_vec(n,d))),
    hg)

def all_q1_decl_certify(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +q: Checker.Q1Decl<n,size>,
    prove: @+d: Index.At(n) -> {Checker.eval_q1_decl(n,size,m,c,q,d) == True{} : Bool}) ->
    {Checker.all_q1_decl(n,size,m,c,q) == True{} : Bool}:
  +ds: Finite.Vec(Index.At(n),n) = Core.indices_vec(n)
  Core.vec_certify_all(n,Checker.vec_q1_decl(n,n,size,m,c,q,ds),i => hbad => (
    +d: Index.At(n) = Finite.get(Index.At(n),n,ds,i)
    false_absurd(Checker.eval_q1_decl(n,size,m,c,q,d),
      Equal.trans(Bool,Checker.eval_q1_decl(n,size,m,c,q,d),
        Finite.get(Bool,n,Checker.vec_q1_decl(n,n,size,m,c,q,ds),i),False{},
        Equal.sym(Bool,Finite.get(Bool,n,Checker.vec_q1_decl(n,n,size,m,c,q,ds),i),
          Checker.eval_q1_decl(n,size,m,c,q,d),get_vec_q1_decl(n,n,size,m,c,q,ds,i)),
        hbad),
      prove(d))
  ))

# Level 1 Obj reflection
def get_vec_q1_obj(+k: Nat, +n: Nat, +size: Nat, +m: Core.Core<n>,
    +c: Candidate.Candidate<n,size>, +q: Checker.Q1Obj<n,size>,
    +js: Finite.Vec(Index.At(size),k), +i: Index.At(k)) ->
    {Finite.get(Bool,k,Checker.vec_q1_obj(k,n,size,m,c,q,js),i) ==
     Checker.eval_q1_obj(n,size,m,c,q,Finite.get(Index.At(size),k,js,i)) : Bool}:
  match k:
    case 0n:
      Index.absurd(
        {Finite.get(Bool,0n,Checker.vec_q1_obj(0n,n,size,m,c,q,js),i) ==
         Checker.eval_q1_obj(n,size,m,c,q,Finite.get(Index.At(size),0n,js,i)) : Bool},i)
    case 1n+p:
      match js:
        case Finite.Cell{j,jt}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{i2}: get_vec_q1_obj(p,n,size,m,c,q,jt,i2)

def all_q1_obj_at(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +q: Checker.Q1Obj<n,size>,
    +hok: {Checker.all_q1_obj(n,size,m,c,q) == True{} : Bool}, +x: Index.At(size)) ->
    {Checker.eval_q1_obj(n,size,m,c,q,x) == True{} : Bool}:
  +xs: Finite.Vec(Index.At(size),size) = Core.indices_vec(size)
  +hg: {Checker.eval_q1_obj(n,size,m,c,q,Finite.get(Index.At(size),size,xs,x)) == True{} : Bool} =
    Equal.trans(Bool,
      Checker.eval_q1_obj(n,size,m,c,q,Finite.get(Index.At(size),size,xs,x)),
      Finite.get(Bool,size,Checker.vec_q1_obj(size,n,size,m,c,q,xs),x),True{},
      Equal.sym(Bool,Finite.get(Bool,size,Checker.vec_q1_obj(size,n,size,m,c,q,xs),x),
        Checker.eval_q1_obj(n,size,m,c,q,Finite.get(Index.At(size),size,xs,x)),
        get_vec_q1_obj(size,n,size,m,c,q,xs,x)),
      Core.vec_all_at(size,Checker.vec_q1_obj(size,n,size,m,c,q,xs),hok,x))
  Equal.trans(Bool,
    Checker.eval_q1_obj(n,size,m,c,q,x),
    Checker.eval_q1_obj(n,size,m,c,q,Finite.get(Index.At(size),size,xs,x)),True{},
    Equal.cong(Index.At(size),Bool,z => Checker.eval_q1_obj(n,size,m,c,q,z),
      x,Finite.get(Index.At(size),size,xs,x),
      Equal.sym(Index.At(size),Finite.get(Index.At(size),size,xs,x),x,Core.get_indices_vec(size,x))),
    hg)

def all_q1_obj_certify(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +q: Checker.Q1Obj<n,size>,
    prove: @+x: Index.At(size) -> {Checker.eval_q1_obj(n,size,m,c,q,x) == True{} : Bool}) ->
    {Checker.all_q1_obj(n,size,m,c,q) == True{} : Bool}:
  +xs: Finite.Vec(Index.At(size),size) = Core.indices_vec(size)
  Core.vec_certify_all(size,Checker.vec_q1_obj(size,n,size,m,c,q,xs),i => hbad => (
    +x: Index.At(size) = Finite.get(Index.At(size),size,xs,i)
    false_absurd(Checker.eval_q1_obj(n,size,m,c,q,x),
      Equal.trans(Bool,Checker.eval_q1_obj(n,size,m,c,q,x),
        Finite.get(Bool,size,Checker.vec_q1_obj(size,n,size,m,c,q,xs),i),False{},
        Equal.sym(Bool,Finite.get(Bool,size,Checker.vec_q1_obj(size,n,size,m,c,q,xs),i),
          Checker.eval_q1_obj(n,size,m,c,q,x),get_vec_q1_obj(size,n,size,m,c,q,xs,i)),
        hbad),
      prove(x))
  ))

# Level 2 Decl reflection
def get_vec_q2_decl(+k: Nat, +n: Nat, +size: Nat, +m: Core.Core<n>,
    +c: Candidate.Candidate<n,size>, +q: Checker.Q2Decl<n,size>,
    +ds: Finite.Vec(Index.At(n),k), +i: Index.At(k)) ->
    {Finite.get(Bool,k,Checker.vec_q2_decl(k,n,size,m,c,q,ds),i) ==
     Checker.eval_q2_decl(n,size,m,c,q,Finite.get(Index.At(n),k,ds,i)) : Bool}:
  match k:
    case 0n:
      Index.absurd(
        {Finite.get(Bool,0n,Checker.vec_q2_decl(0n,n,size,m,c,q,ds),i) ==
         Checker.eval_q2_decl(n,size,m,c,q,Finite.get(Index.At(n),0n,ds,i)) : Bool},i)
    case 1n+p:
      match ds:
        case Finite.Cell{d,dt}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{j}: get_vec_q2_decl(p,n,size,m,c,q,dt,j)

def all_q2_decl_at(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +q: Checker.Q2Decl<n,size>,
    +hok: {Checker.all_q2_decl(n,size,m,c,q) == True{} : Bool}, +d: Index.At(n)) ->
    {Checker.eval_q2_decl(n,size,m,c,q,d) == True{} : Bool}:
  +ds: Finite.Vec(Index.At(n),n) = Core.indices_vec(n)
  +hg: {Checker.eval_q2_decl(n,size,m,c,q,Finite.get(Index.At(n),n,ds,d)) == True{} : Bool} =
    Equal.trans(Bool,
      Checker.eval_q2_decl(n,size,m,c,q,Finite.get(Index.At(n),n,ds,d)),
      Finite.get(Bool,n,Checker.vec_q2_decl(n,n,size,m,c,q,ds),d),True{},
      Equal.sym(Bool,Finite.get(Bool,n,Checker.vec_q2_decl(n,n,size,m,c,q,ds),d),
        Checker.eval_q2_decl(n,size,m,c,q,Finite.get(Index.At(n),n,ds,d)),
        get_vec_q2_decl(n,n,size,m,c,q,ds,d)),
      Core.vec_all_at(n,Checker.vec_q2_decl(n,n,size,m,c,q,ds),hok,d))
  Equal.trans(Bool,
    Checker.eval_q2_decl(n,size,m,c,q,d),
    Checker.eval_q2_decl(n,size,m,c,q,Finite.get(Index.At(n),n,ds,d)),True{},
    Equal.cong(Index.At(n),Bool,z => Checker.eval_q2_decl(n,size,m,c,q,z),
      d,Finite.get(Index.At(n),n,ds,d),
      Equal.sym(Index.At(n),Finite.get(Index.At(n),n,ds,d),d,Core.get_indices_vec(n,d))),
    hg)

def all_q2_decl_certify(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +q: Checker.Q2Decl<n,size>,
    prove: @+d: Index.At(n) -> {Checker.eval_q2_decl(n,size,m,c,q,d) == True{} : Bool}) ->
    {Checker.all_q2_decl(n,size,m,c,q) == True{} : Bool}:
  +ds: Finite.Vec(Index.At(n),n) = Core.indices_vec(n)
  Core.vec_certify_all(n,Checker.vec_q2_decl(n,n,size,m,c,q,ds),i => hbad => (
    +d: Index.At(n) = Finite.get(Index.At(n),n,ds,i)
    false_absurd(Checker.eval_q2_decl(n,size,m,c,q,d),
      Equal.trans(Bool,Checker.eval_q2_decl(n,size,m,c,q,d),
        Finite.get(Bool,n,Checker.vec_q2_decl(n,n,size,m,c,q,ds),i),False{},
        Equal.sym(Bool,Finite.get(Bool,n,Checker.vec_q2_decl(n,n,size,m,c,q,ds),i),
          Checker.eval_q2_decl(n,size,m,c,q,d),get_vec_q2_decl(n,n,size,m,c,q,ds,i)),
        hbad),
      prove(d))
  ))

# Level 2 Obj reflection
def get_vec_q2_obj(+k: Nat, +n: Nat, +size: Nat, +m: Core.Core<n>,
    +c: Candidate.Candidate<n,size>, +q: Checker.Q2Obj<n,size>,
    +js: Finite.Vec(Index.At(size),k), +i: Index.At(k)) ->
    {Finite.get(Bool,k,Checker.vec_q2_obj(k,n,size,m,c,q,js),i) ==
     Checker.eval_q2_obj(n,size,m,c,q,Finite.get(Index.At(size),k,js,i)) : Bool}:
  match k:
    case 0n:
      Index.absurd(
        {Finite.get(Bool,0n,Checker.vec_q2_obj(0n,n,size,m,c,q,js),i) ==
         Checker.eval_q2_obj(n,size,m,c,q,Finite.get(Index.At(size),0n,js,i)) : Bool},i)
    case 1n+p:
      match js:
        case Finite.Cell{j,jt}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{i2}: get_vec_q2_obj(p,n,size,m,c,q,jt,i2)

def all_q2_obj_at(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +q: Checker.Q2Obj<n,size>,
    +hok: {Checker.all_q2_obj(n,size,m,c,q) == True{} : Bool}, +x: Index.At(size)) ->
    {Checker.eval_q2_obj(n,size,m,c,q,x) == True{} : Bool}:
  +xs: Finite.Vec(Index.At(size),size) = Core.indices_vec(size)
  +hg: {Checker.eval_q2_obj(n,size,m,c,q,Finite.get(Index.At(size),size,xs,x)) == True{} : Bool} =
    Equal.trans(Bool,
      Checker.eval_q2_obj(n,size,m,c,q,Finite.get(Index.At(size),size,xs,x)),
      Finite.get(Bool,size,Checker.vec_q2_obj(size,n,size,m,c,q,xs),x),True{},
      Equal.sym(Bool,Finite.get(Bool,size,Checker.vec_q2_obj(size,n,size,m,c,q,xs),x),
        Checker.eval_q2_obj(n,size,m,c,q,Finite.get(Index.At(size),size,xs,x)),
        get_vec_q2_obj(size,n,size,m,c,q,xs,x)),
      Core.vec_all_at(size,Checker.vec_q2_obj(size,n,size,m,c,q,xs),hok,x))
  Equal.trans(Bool,
    Checker.eval_q2_obj(n,size,m,c,q,x),
    Checker.eval_q2_obj(n,size,m,c,q,Finite.get(Index.At(size),size,xs,x)),True{},
    Equal.cong(Index.At(size),Bool,z => Checker.eval_q2_obj(n,size,m,c,q,z),
      x,Finite.get(Index.At(size),size,xs,x),
      Equal.sym(Index.At(size),Finite.get(Index.At(size),size,xs,x),x,Core.get_indices_vec(size,x))),
    hg)

def all_q2_obj_certify(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +q: Checker.Q2Obj<n,size>,
    prove: @+x: Index.At(size) -> {Checker.eval_q2_obj(n,size,m,c,q,x) == True{} : Bool}) ->
    {Checker.all_q2_obj(n,size,m,c,q) == True{} : Bool}:
  +xs: Finite.Vec(Index.At(size),size) = Core.indices_vec(size)
  Core.vec_certify_all(size,Checker.vec_q2_obj(size,n,size,m,c,q,xs),i => hbad => (
    +x: Index.At(size) = Finite.get(Index.At(size),size,xs,i)
    false_absurd(Checker.eval_q2_obj(n,size,m,c,q,x),
      Equal.trans(Bool,Checker.eval_q2_obj(n,size,m,c,q,x),
        Finite.get(Bool,size,Checker.vec_q2_obj(size,n,size,m,c,q,xs),i),False{},
        Equal.sym(Bool,Finite.get(Bool,size,Checker.vec_q2_obj(size,n,size,m,c,q,xs),i),
          Checker.eval_q2_obj(n,size,m,c,q,x),get_vec_q2_obj(size,n,size,m,c,q,xs,i)),
        hbad),
      prove(x))
  ))

# Level 3 Decl reflection
def get_vec_q3_decl(+k: Nat, +n: Nat, +size: Nat, +m: Core.Core<n>,
    +c: Candidate.Candidate<n,size>, +q: Checker.Q3Decl,
    +ds: Finite.Vec(Index.At(n),k), +i: Index.At(k)) ->
    {Finite.get(Bool,k,Checker.vec_q3_decl(k,n,size,m,c,q,ds),i) ==
     Checker.eval_q3_decl(n,size,m,c,q,Finite.get(Index.At(n),k,ds,i)) : Bool}:
  match k:
    case 0n:
      Index.absurd(
        {Finite.get(Bool,0n,Checker.vec_q3_decl(0n,n,size,m,c,q,ds),i) ==
         Checker.eval_q3_decl(n,size,m,c,q,Finite.get(Index.At(n),0n,ds,i)) : Bool},i)
    case 1n+p:
      match ds:
        case Finite.Cell{d,dt}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{j}: get_vec_q3_decl(p,n,size,m,c,q,dt,j)

def all_q3_decl_at(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +q: Checker.Q3Decl,
    +hok: {Checker.all_q3_decl(n,size,m,c,q) == True{} : Bool}, +d: Index.At(n)) ->
    {Checker.eval_q3_decl(n,size,m,c,q,d) == True{} : Bool}:
  +ds: Finite.Vec(Index.At(n),n) = Core.indices_vec(n)
  +hg: {Checker.eval_q3_decl(n,size,m,c,q,Finite.get(Index.At(n),n,ds,d)) == True{} : Bool} =
    Equal.trans(Bool,
      Checker.eval_q3_decl(n,size,m,c,q,Finite.get(Index.At(n),n,ds,d)),
      Finite.get(Bool,n,Checker.vec_q3_decl(n,n,size,m,c,q,ds),d),True{},
      Equal.sym(Bool,Finite.get(Bool,n,Checker.vec_q3_decl(n,n,size,m,c,q,ds),d),
        Checker.eval_q3_decl(n,size,m,c,q,Finite.get(Index.At(n),n,ds,d)),
        get_vec_q3_decl(n,n,size,m,c,q,ds,d)),
      Core.vec_all_at(n,Checker.vec_q3_decl(n,n,size,m,c,q,ds),hok,d))
  Equal.trans(Bool,
    Checker.eval_q3_decl(n,size,m,c,q,d),
    Checker.eval_q3_decl(n,size,m,c,q,Finite.get(Index.At(n),n,ds,d)),True{},
    Equal.cong(Index.At(n),Bool,z => Checker.eval_q3_decl(n,size,m,c,q,z),
      d,Finite.get(Index.At(n),n,ds,d),
      Equal.sym(Index.At(n),Finite.get(Index.At(n),n,ds,d),d,Core.get_indices_vec(n,d))),
    hg)

def all_q3_decl_certify(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +q: Checker.Q3Decl,
    prove: @+d: Index.At(n) -> {Checker.eval_q3_decl(n,size,m,c,q,d) == True{} : Bool}) ->
    {Checker.all_q3_decl(n,size,m,c,q) == True{} : Bool}:
  +ds: Finite.Vec(Index.At(n),n) = Core.indices_vec(n)
  Core.vec_certify_all(n,Checker.vec_q3_decl(n,n,size,m,c,q,ds),i => hbad => (
    +d: Index.At(n) = Finite.get(Index.At(n),n,ds,i)
    false_absurd(Checker.eval_q3_decl(n,size,m,c,q,d),
      Equal.trans(Bool,Checker.eval_q3_decl(n,size,m,c,q,d),
        Finite.get(Bool,n,Checker.vec_q3_decl(n,n,size,m,c,q,ds),i),False{},
        Equal.sym(Bool,Finite.get(Bool,n,Checker.vec_q3_decl(n,n,size,m,c,q,ds),i),
          Checker.eval_q3_decl(n,size,m,c,q,d),get_vec_q3_decl(n,n,size,m,c,q,ds,i)),
        hbad),
      prove(d))
  ))

# ============================================================================
# Section 2: Per-Clause Soundness & Completeness (All 10 Clauses)
# ============================================================================

# --- 1. Typed ---
def check_contains_typed_sound(+n: Nat, +size: Nat, +m: Core.Core<n>,
    +c: Candidate.Candidate<n,size>,
    +hok: {Checker.all_q3_decl(n,size,m,c,Checker.Q3ContainsTyped{}) == True{} : Bool}) ->
    Structural.ContainsTyped(n,Index.At(size),m,Candidate.realize(n,size,c)):
  d => p => x => hmem => (
    +hd: {Checker.all_q1_obj(n,size,m,c,Checker.Q1ContainsTypedP{d}) == True{} : Bool} =
      all_q3_decl_at(n,size,m,c,Checker.Q3ContainsTyped{},hok,d)
    +hp: {Checker.all_q0_obj(n,size,m,c,Checker.Q0ContainsTypedX{d,p}) == True{} : Bool} =
      all_q1_obj_at(n,size,m,c,Checker.Q1ContainsTypedP{d},hd,p)
    +hx: {Checker.eval_q0_obj(n,size,m,c,Checker.Q0ContainsTypedX{d,p},x) == True{} : Bool} =
      all_q0_obj_at(n,size,m,c,Checker.Q0ContainsTypedX{d,p},hp,x)
    +hand: {Bool.and(Candidate.head_bit(n,size,c,d,x),
        Checker.opt_head_bit(n,size,c,Core.row_parent(n,m,d),p)) == True{} : Bool} =
      DecideWF.imp_sound(Candidate.contains_bit(n,size,c,d,p,x),
        Bool.and(Candidate.head_bit(n,size,c,d,x),
          Checker.opt_head_bit(n,size,c,Core.row_parent(n,m,d),p)),
        hx,Candidate.in_contains_to(n,size,c,d,p,x,hmem))
    (Candidate.in_head_of(n,size,c,d,x,
       Lookup.and_left(Candidate.head_bit(n,size,c,d,x),
         Checker.opt_head_bit(n,size,c,Core.row_parent(n,m,d),p),hand)),
     opt_head_sound(n,size,c,Core.row_parent(n,m,d),p,
       Lookup.and_right(Candidate.head_bit(n,size,c,d,x),
         Checker.opt_head_bit(n,size,c,Core.row_parent(n,m,d),p),hand)))
  )

def check_deref_typed_sound(+n: Nat, +size: Nat, +m: Core.Core<n>,
    +c: Candidate.Candidate<n,size>,
    +hok: {Checker.all_q3_decl(n,size,m,c,Checker.Q3DerefTyped{}) == True{} : Bool}) ->
    Structural.DerefTyped(n,Index.At(size),m,Candidate.realize(n,size,c)):
  d => x => t => hmem => (
    +hd: {Checker.all_q1_obj(n,size,m,c,Checker.Q1DerefTypedX{d}) == True{} : Bool} =
      all_q3_decl_at(n,size,m,c,Checker.Q3DerefTyped{},hok,d)
    +hx: {Checker.all_q0_obj(n,size,m,c,Checker.Q0DerefTypedT{d,x}) == True{} : Bool} =
      all_q1_obj_at(n,size,m,c,Checker.Q1DerefTypedX{d},hd,x)
    +ht: {Checker.eval_q0_obj(n,size,m,c,Checker.Q0DerefTypedT{d,x},t) == True{} : Bool} =
      all_q0_obj_at(n,size,m,c,Checker.Q0DerefTypedT{d,x},hx,t)
    +hand: {Bool.and(Candidate.head_bit(n,size,c,d,x),
        Checker.opt_head_bit(n,size,c,Core.row_target(n,m,d),t)) == True{} : Bool} =
      DecideWF.imp_sound(Candidate.deref_bit(n,size,c,d,x,t),
        Bool.and(Candidate.head_bit(n,size,c,d,x),
          Checker.opt_head_bit(n,size,c,Core.row_target(n,m,d),t)),
        ht,Candidate.in_deref_to(n,size,c,d,x,t,hmem))
    (Candidate.in_head_of(n,size,c,d,x,
       Lookup.and_left(Candidate.head_bit(n,size,c,d,x),
         Checker.opt_head_bit(n,size,c,Core.row_target(n,m,d),t),hand)),
     opt_head_sound(n,size,c,Core.row_target(n,m,d),t,
       Lookup.and_right(Candidate.head_bit(n,size,c,d,x),
         Checker.opt_head_bit(n,size,c,Core.row_target(n,m,d),t),hand)))
  )

# [proof->req~clafer-finite-checker~1]
def check_typed_sound(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +hok: {Checker.check_typed(n,size,m,c) == True{} : Bool}) ->
    Structural.Typed(n,Index.At(size),m,Candidate.realize(n,size,c)):
  (check_contains_typed_sound(n,size,m,c,
     Lookup.and_left(Checker.all_q3_decl(n,size,m,c,Checker.Q3ContainsTyped{}),
       Checker.all_q3_decl(n,size,m,c,Checker.Q3DerefTyped{}),hok)),
   check_deref_typed_sound(n,size,m,c,
     Lookup.and_right(Checker.all_q3_decl(n,size,m,c,Checker.Q3ContainsTyped{}),
       Checker.all_q3_decl(n,size,m,c,Checker.Q3DerefTyped{}),hok)))

def ctyped_complete_res(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), +p: Index.At(size), +x: Index.At(size),
    res: Structural.InHead(n,Index.At(size),Candidate.realize(n,size,c),d,x) &
      (&k: Index.At(n) ->
        ({Core.row_parent(n,m,d) == Some{k} : Maybe<&2,Index.At(n)>} &
         Structural.InHead(n,Index.At(size),Candidate.realize(n,size,c),k,p)))) ->
    {Bool.and(Candidate.head_bit(n,size,c,d,x),
       Checker.opt_head_bit(n,size,c,Core.row_parent(n,m,d),p)) == True{} : Bool}:
  match res:
    case (hdx,(+k,(hpar,hkp))):
      Lookup.and_join(
        Candidate.head_bit(n,size,c,d,x),
        Checker.opt_head_bit(n,size,c,Core.row_parent(n,m,d),p),
        Candidate.in_head_to(n,size,c,d,x,hdx),
        opt_head_complete(n,size,c,Core.row_parent(n,m,d),k,p,hpar,hkp))

def dtyped_complete_res(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), +x: Index.At(size), +t: Index.At(size),
    res: Structural.InHead(n,Index.At(size),Candidate.realize(n,size,c),d,x) &
      (&k: Index.At(n) ->
        ({Core.row_target(n,m,d) == Some{k} : Maybe<&2,Index.At(n)>} &
         Structural.InHead(n,Index.At(size),Candidate.realize(n,size,c),k,t)))) ->
    {Bool.and(Candidate.head_bit(n,size,c,d,x),
       Checker.opt_head_bit(n,size,c,Core.row_target(n,m,d),t)) == True{} : Bool}:
  match res:
    case (hdx,(+k,(htgt,hkt))):
      Lookup.and_join(
        Candidate.head_bit(n,size,c,d,x),
        Checker.opt_head_bit(n,size,c,Core.row_target(n,m,d),t),
        Candidate.in_head_to(n,size,c,d,x,hdx),
        opt_head_complete(n,size,c,Core.row_target(n,m,d),k,t,htgt,hkt))

# [proof->req~clafer-finite-checker~1]
def check_typed_complete(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    typed: Structural.Typed(n,Index.At(size),m,Candidate.realize(n,size,c))) ->
    {Checker.check_typed(n,size,m,c) == True{} : Bool}:
  match typed:
    case (ct,dt):
      Lookup.and_join(
        Checker.all_q3_decl(n,size,m,c,Checker.Q3ContainsTyped{}),
        Checker.all_q3_decl(n,size,m,c,Checker.Q3DerefTyped{}),
        all_q3_decl_certify(n,size,m,c,Checker.Q3ContainsTyped{},d =>
          all_q1_obj_certify(n,size,m,c,Checker.Q1ContainsTypedP{d},p =>
            all_q0_obj_certify(n,size,m,c,Checker.Q0ContainsTypedX{d,p},x =>
              imp_complete(Candidate.contains_bit(n,size,c,d,p,x),
                Bool.and(Candidate.head_bit(n,size,c,d,x),
                  Checker.opt_head_bit(n,size,c,Core.row_parent(n,m,d),p)),
                hc => ctyped_complete_res(n,size,m,c,d,p,x,
                  ct(d,p,x,Candidate.in_contains_of(n,size,c,d,p,x,hc))))))),
        all_q3_decl_certify(n,size,m,c,Checker.Q3DerefTyped{},d =>
          all_q1_obj_certify(n,size,m,c,Checker.Q1DerefTypedX{d},x =>
            all_q0_obj_certify(n,size,m,c,Checker.Q0DerefTypedT{d,x},t =>
              imp_complete(Candidate.deref_bit(n,size,c,d,x,t),
                Bool.and(Candidate.head_bit(n,size,c,d,x),
                  Checker.opt_head_bit(n,size,c,Core.row_target(n,m,d),t)),
                hd => dtyped_complete_res(n,size,m,c,d,x,t,
                  dt(d,x,t,Candidate.in_deref_of(n,size,c,d,x,t,hd))))))))

# --- 2. Rooted ---
def root_cover_sound_wit(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +x: Index.At(size),
    wit: Q0DeclWit<n,size,m,c,Checker.Q0NonRootHead{x}>) ->
    (&d: Index.At(n) ->
      (({d == Core.core_root(n,m) : Index.At(n)} -> Empty) &
       Structural.InHead(n,Index.At(size),Candidate.realize(n,size,c),d,x))):
  match wit:
    case Q0DeclWit{d,hd}:
      +d: Index.At(n) = d
      +hd: {Checker.eval_q0_decl(n,size,m,c,Checker.Q0NonRootHead{x},d) == True{} : Bool} = hd
      (d,
       (heq => not_idx_eq_neq(n,d,Core.core_root(n,m),
          Lookup.and_left(Bool.not(Core.idx_eq(n,d,Core.core_root(n,m))),
            Candidate.head_bit(n,size,c,d,x),hd),heq),
        Candidate.in_head_of(n,size,c,d,x,
          Lookup.and_right(Bool.not(Core.idx_eq(n,d,Core.core_root(n,m))),
            Candidate.head_bit(n,size,c,d,x),hd))))

def root_cover_sound_step(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +x: Index.At(size),
    sp: Either<&2,&2,{Core.idx_eq(size,x,Candidate.cand_root(n,size,c)) == True{} : Bool},
      {Checker.any_q0_decl(n,size,m,c,Checker.Q0NonRootHead{x}) == True{} : Bool}>) ->
    Either<&1,&1,{x == Candidate.cand_root(n,size,c) : Index.At(size)},
      &d: Index.At(n) ->
        (({d == Core.core_root(n,m) : Index.At(n)} -> Empty) &
         Structural.InHead(n,Index.At(size),Candidate.realize(n,size,c),d,x))>:
  match sp:
    case Inl{heq}: Inl{Core.idx_eq_sound(size,x,Candidate.cand_root(n,size,c),heq)}
    case Inr{hany}:
      Inr{root_cover_sound_wit(n,size,m,c,x,
        any_q0_decl_witness(n,size,m,c,Checker.Q0NonRootHead{x},hany))}

# [proof->req~clafer-finite-checker~1]
def check_rooted_sound(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +hok: {Checker.check_rooted(n,size,m,c) == True{} : Bool}) ->
    Structural.Rooted(n,Index.At(size),m,Candidate.realize(n,size,c)):
  +p1: Bool = Candidate.head_bit(n,size,c,Core.core_root(n,m),Candidate.cand_root(n,size,c))
  +p2: Bool = Checker.all_q0_obj(n,size,m,c,Checker.Q0RootOnly{})
  +p3: Bool = Checker.all_q0_decl(n,size,m,c,Checker.Q0RootNotOther{})
  +p4: Bool = Checker.all_q1_obj(n,size,m,c,Checker.Q1RootCover{})
  +h12: {Bool.and(p1,p2) == True{} : Bool} = Lookup.and_left(Bool.and(p1,p2),Bool.and(p3,p4),hok)
  +h34: {Bool.and(p3,p4) == True{} : Bool} = Lookup.and_right(Bool.and(p1,p2),Bool.and(p3,p4),hok)
  +h1: {p1 == True{} : Bool} = Lookup.and_left(p1,p2,h12)
  +h2: {p2 == True{} : Bool} = Lookup.and_right(p1,p2,h12)
  +h3: {p3 == True{} : Bool} = Lookup.and_left(p3,p4,h34)
  +h4: {p4 == True{} : Bool} = Lookup.and_right(p3,p4,h34)
  ((Candidate.in_head_of(n,size,c,Core.core_root(n,m),Candidate.cand_root(n,size,c),h1),
    x => hmem =>
      Core.idx_eq_sound(size,x,Candidate.cand_root(n,size,c),
        DecideWF.imp_sound(Candidate.head_bit(n,size,c,Core.core_root(n,m),x),
          Core.idx_eq(size,x,Candidate.cand_root(n,size,c)),
          all_q0_obj_at(n,size,m,c,Checker.Q0RootOnly{},h2,x),
          Candidate.in_head_to(n,size,c,Core.core_root(n,m),x,hmem)))),
   (d => hne => hmem =>
      not_sound(Candidate.head_bit(n,size,c,d,Candidate.cand_root(n,size,c)),
        DecideWF.imp_sound(Bool.not(Core.idx_eq(n,d,Core.core_root(n,m))),
          Bool.not(Candidate.head_bit(n,size,c,d,Candidate.cand_root(n,size,c))),
          all_q0_decl_at(n,size,m,c,Checker.Q0RootNotOther{},h3,d),
          idx_neq_not_eq(n,d,Core.core_root(n,m),hne)),
        Candidate.in_head_to(n,size,c,d,Candidate.cand_root(n,size,c),hmem)),
    x =>
      root_cover_sound_step(n,size,m,c,x,
        or_split(Core.idx_eq(size,x,Candidate.cand_root(n,size,c)),
          Checker.any_q0_decl(n,size,m,c,Checker.Q0NonRootHead{x}),
          all_q1_obj_at(n,size,m,c,Checker.Q1RootCover{},h4,x)))))

def root_cover_complete_step(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +x: Index.At(size),
    sp: Either<&1,&1,{x == Candidate.cand_root(n,size,c) : Index.At(size)},
      &d: Index.At(n) ->
        (({d == Core.core_root(n,m) : Index.At(n)} -> Empty) &
         Structural.InHead(n,Index.At(size),Candidate.realize(n,size,c),d,x))>) ->
    {Checker.eval_q1_obj(n,size,m,c,Checker.Q1RootCover{},x) == True{} : Bool}:
  match sp:
    case Inl{heq}:
      Core.or_left_true(Core.idx_eq(size,x,Candidate.cand_root(n,size,c)),
        Checker.any_q0_decl(n,size,m,c,Checker.Q0NonRootHead{x}),
        Core.idx_eq_complete(size,x,Candidate.cand_root(n,size,c),heq))
    case Inr{(+d,(hne,hmem))}:
      Core.or_right_true(Core.idx_eq(size,x,Candidate.cand_root(n,size,c)),
        Checker.any_q0_decl(n,size,m,c,Checker.Q0NonRootHead{x}),
        any_q0_decl_complete(n,size,m,c,Checker.Q0NonRootHead{x},d,
          Lookup.and_join(Bool.not(Core.idx_eq(n,d,Core.core_root(n,m))),
            Candidate.head_bit(n,size,c,d,x),
            idx_neq_not_eq(n,d,Core.core_root(n,m),hne),
            Candidate.in_head_to(n,size,c,d,x,hmem))))

# [proof->req~clafer-finite-checker~1]
def check_rooted_complete(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    rooted: Structural.Rooted(n,Index.At(size),m,Candidate.realize(n,size,c))) ->
    {Checker.check_rooted(n,size,m,c) == True{} : Bool}:
  match rooted:
    case ((hroot_in,root_only),(no_nonroot,cover)):
      +p1: Bool = Candidate.head_bit(n,size,c,Core.core_root(n,m),Candidate.cand_root(n,size,c))
      +p2: Bool = Checker.all_q0_obj(n,size,m,c,Checker.Q0RootOnly{})
      +p3: Bool = Checker.all_q0_decl(n,size,m,c,Checker.Q0RootNotOther{})
      +p4: Bool = Checker.all_q1_obj(n,size,m,c,Checker.Q1RootCover{})
      Lookup.and_join(Bool.and(p1,p2),Bool.and(p3,p4),
        Lookup.and_join(p1,p2,
          Candidate.in_head_to(n,size,c,Core.core_root(n,m),Candidate.cand_root(n,size,c),hroot_in),
          all_q0_obj_certify(n,size,m,c,Checker.Q0RootOnly{},x =>
            imp_complete(Candidate.head_bit(n,size,c,Core.core_root(n,m),x),
              Core.idx_eq(size,x,Candidate.cand_root(n,size,c)),
              hx => Core.idx_eq_complete(size,x,Candidate.cand_root(n,size,c),
                root_only(x,Candidate.in_head_of(n,size,c,Core.core_root(n,m),x,hx)))))),
        Lookup.and_join(p3,p4,
          all_q0_decl_certify(n,size,m,c,Checker.Q0RootNotOther{},d =>
            imp_complete(Bool.not(Core.idx_eq(n,d,Core.core_root(n,m))),
              Bool.not(Candidate.head_bit(n,size,c,d,Candidate.cand_root(n,size,c))),
              hnot => not_complete(Candidate.head_bit(n,size,c,d,Candidate.cand_root(n,size,c)),
                hd => no_nonroot(d,heq => not_idx_eq_neq(n,d,Core.core_root(n,m),hnot,heq),
                  Candidate.in_head_of(n,size,c,d,Candidate.cand_root(n,size,c),hd))))),
          all_q1_obj_certify(n,size,m,c,Checker.Q1RootCover{},x =>
            root_cover_complete_step(n,size,m,c,x,cover(x)))))

# --- 3. Inherits ---
# [proof->req~clafer-finite-checker~1]
def check_inherits_sound(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +hok: {Checker.check_inherits(n,size,m,c) == True{} : Bool}) ->
    Structural.Inherits(n,Index.At(size),m,Candidate.realize(n,size,c)):
  d => sup => hsup => x => hdx => (
    +hd: {Checker.inherits_opt(n,size,m,c,d,Core.row_super(n,m,d)) == True{} : Bool} =
      all_q3_decl_at(n,size,m,c,Checker.Q3Inherits{},hok,d)
    +hopt: {Checker.all_q0_obj(n,size,m,c,Checker.Q0Inherits{d,sup}) == True{} : Bool} =
      Equal.trans(Bool,
        Checker.all_q0_obj(n,size,m,c,Checker.Q0Inherits{d,sup}),
        Checker.inherits_opt(n,size,m,c,d,Core.row_super(n,m,d)),True{},
        Equal.cong(Maybe<&2,Index.At(n)>,Bool,o => Checker.inherits_opt(n,size,m,c,d,o),
          Some{sup},Core.row_super(n,m,d),
          Equal.sym(Maybe<&2,Index.At(n)>,Core.row_super(n,m,d),Some{sup},hsup)),
        hd)
    Candidate.in_head_of(n,size,c,sup,x,
      DecideWF.imp_sound(Candidate.head_bit(n,size,c,d,x),Candidate.head_bit(n,size,c,sup,x),
        all_q0_obj_at(n,size,m,c,Checker.Q0Inherits{d,sup},hopt,x),
        Candidate.in_head_to(n,size,c,d,x,hdx)))
  )

def inherits_complete_opt(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), +sup_opt: Maybe<&2,Index.At(n)>,
    +hsup: {Core.row_super(n,m,d) == sup_opt : Maybe<&2,Index.At(n)>},
    inh_d: Structural.InheritsAt(n,Index.At(size),m,Candidate.realize(n,size,c),d)) ->
    {Checker.inherits_opt(n,size,m,c,d,Core.row_super(n,m,d)) == True{} : Bool}:
  match sup_opt:
    case None{}:
      Equal.cong(Maybe<&2,Index.At(n)>,Bool,o => Checker.inherits_opt(n,size,m,c,d,o),
        Core.row_super(n,m,d),None{},hsup)
    case Some{sup}:
      Equal.trans(Bool,
        Checker.inherits_opt(n,size,m,c,d,Core.row_super(n,m,d)),
        Checker.all_q0_obj(n,size,m,c,Checker.Q0Inherits{d,sup}),True{},
        Equal.cong(Maybe<&2,Index.At(n)>,Bool,o => Checker.inherits_opt(n,size,m,c,d,o),
          Core.row_super(n,m,d),Some{sup},hsup),
        all_q0_obj_certify(n,size,m,c,Checker.Q0Inherits{d,sup},x =>
          imp_complete(Candidate.head_bit(n,size,c,d,x),Candidate.head_bit(n,size,c,sup,x),
            hdx => Candidate.in_head_to(n,size,c,sup,x,
              inh_d(sup,hsup,x,Candidate.in_head_of(n,size,c,d,x,hdx))))))

# [proof->req~clafer-finite-checker~1]
def check_inherits_complete(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    inh: Structural.Inherits(n,Index.At(size),m,Candidate.realize(n,size,c))) ->
    {Checker.check_inherits(n,size,m,c) == True{} : Bool}:
  all_q3_decl_certify(n,size,m,c,Checker.Q3Inherits{},d =>
    inherits_complete_opt(n,size,m,c,d,Core.row_super(n,m,d),{==},inh(d)))

# --- 4. Abstracts ---
def abstract_cover_sound_wit(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), +x: Index.At(size),
    wit: Q0DeclWit<n,size,m,c,Checker.Q0AbstractSub{d,x}>) ->
    (&e: Index.At(n) ->
      ({Core.row_super(n,m,e) == Some{d} : Maybe<&2,Index.At(n)>} &
       Structural.InHead(n,Index.At(size),Candidate.realize(n,size,c),e,x))):
  match wit:
    case Q0DeclWit{e,he}:
      +e: Index.At(n) = e
      +he: {Checker.eval_q0_decl(n,size,m,c,Checker.Q0AbstractSub{d,x},e) == True{} : Bool} = he
      (e,
       (Core.opt_idx_eq_sound(n,Core.row_super(n,m,e),Some{d},
          Lookup.and_left(Core.opt_idx_eq(n,Core.row_super(n,m,e),Some{d}),
            Candidate.head_bit(n,size,c,e,x),he)),
        Candidate.in_head_of(n,size,c,e,x,
          Lookup.and_right(Core.opt_idx_eq(n,Core.row_super(n,m,e),Some{d}),
            Candidate.head_bit(n,size,c,e,x),he))))

# [proof->req~clafer-finite-checker~1]
def check_abstracts_sound(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +hok: {Checker.check_abstracts(n,size,m,c) == True{} : Bool}) ->
    Structural.Abstracts(n,Index.At(size),m,Candidate.realize(n,size,c)):
  d => habs => (
    +hd: {Checker.abstracts_flag(n,size,m,c,d,Core.row_abstract(n,m,d)) == True{} : Bool} =
      all_q3_decl_at(n,size,m,c,Checker.Q3Abstracts{},hok,d)
    +hpair: {Bool.and(Checker.all_q1_obj(n,size,m,c,Checker.Q1AbstractCover{d}),
        Checker.all_q2_decl(n,size,m,c,Checker.Q2AbstractDisjE1{d})) == True{} : Bool} =
      Equal.trans(Bool,
        Bool.and(Checker.all_q1_obj(n,size,m,c,Checker.Q1AbstractCover{d}),
          Checker.all_q2_decl(n,size,m,c,Checker.Q2AbstractDisjE1{d})),
        Checker.abstracts_flag(n,size,m,c,d,Core.row_abstract(n,m,d)),True{},
        Equal.cong(Bool,Bool,b => Checker.abstracts_flag(n,size,m,c,d,b),
          True{},Core.row_abstract(n,m,d),
          Equal.sym(Bool,Core.row_abstract(n,m,d),True{},habs)),
        hd)
    +hcov: {Checker.all_q1_obj(n,size,m,c,Checker.Q1AbstractCover{d}) == True{} : Bool} =
      Lookup.and_left(Checker.all_q1_obj(n,size,m,c,Checker.Q1AbstractCover{d}),
        Checker.all_q2_decl(n,size,m,c,Checker.Q2AbstractDisjE1{d}),hpair)
    +hdisj: {Checker.all_q2_decl(n,size,m,c,Checker.Q2AbstractDisjE1{d}) == True{} : Bool} =
      Lookup.and_right(Checker.all_q1_obj(n,size,m,c,Checker.Q1AbstractCover{d}),
        Checker.all_q2_decl(n,size,m,c,Checker.Q2AbstractDisjE1{d}),hpair)
    (x => hdx =>
       abstract_cover_sound_wit(n,size,m,c,d,x,
         any_q0_decl_witness(n,size,m,c,Checker.Q0AbstractSub{d,x},
           DecideWF.imp_sound(Candidate.head_bit(n,size,c,d,x),
             Checker.any_q0_decl(n,size,m,c,Checker.Q0AbstractSub{d,x}),
             all_q1_obj_at(n,size,m,c,Checker.Q1AbstractCover{d},hcov,x),
             Candidate.in_head_to(n,size,c,d,x,hdx)))),
     e1 => e2 => he1 => he2 => hne => x => hx1 => hx2 => (
       +hq1: {Checker.all_q1_decl(n,size,m,c,Checker.Q1AbstractDisjE2{d,e1}) == True{} : Bool} =
         DecideWF.imp_sound(Core.opt_idx_eq(n,Core.row_super(n,m,e1),Some{d}),
           Checker.all_q1_decl(n,size,m,c,Checker.Q1AbstractDisjE2{d,e1}),
           all_q2_decl_at(n,size,m,c,Checker.Q2AbstractDisjE1{d},hdisj,e1),
           Core.opt_idx_eq_complete(n,Core.row_super(n,m,e1),Some{d},he1))
       +hq0: {Checker.all_q0_obj(n,size,m,c,Checker.Q0DisjPair{e1,e2}) == True{} : Bool} =
         DecideWF.imp_sound(
           Bool.and(Core.opt_idx_eq(n,Core.row_super(n,m,e2),Some{d}),Bool.not(Core.idx_eq(n,e1,e2))),
           Checker.all_q0_obj(n,size,m,c,Checker.Q0DisjPair{e1,e2}),
           all_q1_decl_at(n,size,m,c,Checker.Q1AbstractDisjE2{d,e1},hq1,e2),
           Lookup.and_join(Core.opt_idx_eq(n,Core.row_super(n,m,e2),Some{d}),Bool.not(Core.idx_eq(n,e1,e2)),
             Core.opt_idx_eq_complete(n,Core.row_super(n,m,e2),Some{d},he2),
             idx_neq_not_eq(n,e1,e2,hne)))
       not_sound(Bool.and(Candidate.head_bit(n,size,c,e1,x),Candidate.head_bit(n,size,c,e2,x)),
         all_q0_obj_at(n,size,m,c,Checker.Q0DisjPair{e1,e2},hq0,x),
         Lookup.and_join(Candidate.head_bit(n,size,c,e1,x),Candidate.head_bit(n,size,c,e2,x),
           Candidate.in_head_to(n,size,c,e1,x,hx1),Candidate.in_head_to(n,size,c,e2,x,hx2)))
     ))
  )

def abstract_cover_complete_wit(+n: Nat, +size: Nat, +m: Core.Core<n>,
    +c: Candidate.Candidate<n,size>, +d: Index.At(n), +x: Index.At(size),
    wit: &e: Index.At(n) ->
      ({Core.row_super(n,m,e) == Some{d} : Maybe<&2,Index.At(n)>} &
       Structural.InHead(n,Index.At(size),Candidate.realize(n,size,c),e,x))) ->
    {Checker.any_q0_decl(n,size,m,c,Checker.Q0AbstractSub{d,x}) == True{} : Bool}:
  match wit:
    case (+e,(hsup,hmem)):
      any_q0_decl_complete(n,size,m,c,Checker.Q0AbstractSub{d,x},e,
        Lookup.and_join(Core.opt_idx_eq(n,Core.row_super(n,m,e),Some{d}),
          Candidate.head_bit(n,size,c,e,x),
          Core.opt_idx_eq_complete(n,Core.row_super(n,m,e),Some{d},hsup),
          Candidate.in_head_to(n,size,c,e,x,hmem)))

def abstracts_complete_pair(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n),
    pair: Structural.AbstractCoverAt(n,Index.At(size),m,Candidate.realize(n,size,c),d) &
      Structural.AbstractDisjointAt(n,Index.At(size),m,Candidate.realize(n,size,c),d)) ->
    {Bool.and(Checker.all_q1_obj(n,size,m,c,Checker.Q1AbstractCover{d}),
       Checker.all_q2_decl(n,size,m,c,Checker.Q2AbstractDisjE1{d})) == True{} : Bool}:
  match pair:
    case (cov,disj):
      Lookup.and_join(
        Checker.all_q1_obj(n,size,m,c,Checker.Q1AbstractCover{d}),
        Checker.all_q2_decl(n,size,m,c,Checker.Q2AbstractDisjE1{d}),
        all_q1_obj_certify(n,size,m,c,Checker.Q1AbstractCover{d},x =>
          imp_complete(Candidate.head_bit(n,size,c,d,x),
            Checker.any_q0_decl(n,size,m,c,Checker.Q0AbstractSub{d,x}),
            hdx => abstract_cover_complete_wit(n,size,m,c,d,x,
              cov(x,Candidate.in_head_of(n,size,c,d,x,hdx))))),
        all_q2_decl_certify(n,size,m,c,Checker.Q2AbstractDisjE1{d},e1 =>
          imp_complete(Core.opt_idx_eq(n,Core.row_super(n,m,e1),Some{d}),
            Checker.all_q1_decl(n,size,m,c,Checker.Q1AbstractDisjE2{d,e1}),
            he1 => all_q1_decl_certify(n,size,m,c,Checker.Q1AbstractDisjE2{d,e1},e2 =>
              imp_complete(
                Bool.and(Core.opt_idx_eq(n,Core.row_super(n,m,e2),Some{d}),Bool.not(Core.idx_eq(n,e1,e2))),
                Checker.all_q0_obj(n,size,m,c,Checker.Q0DisjPair{e1,e2}),
                h2 => all_q0_obj_certify(n,size,m,c,Checker.Q0DisjPair{e1,e2},x =>
                  not_complete(Bool.and(Candidate.head_bit(n,size,c,e1,x),Candidate.head_bit(n,size,c,e2,x)),
                    hb => disj(e1,e2,
                      Core.opt_idx_eq_sound(n,Core.row_super(n,m,e1),Some{d},he1),
                      Core.opt_idx_eq_sound(n,Core.row_super(n,m,e2),Some{d},
                        Lookup.and_left(Core.opt_idx_eq(n,Core.row_super(n,m,e2),Some{d}),
                          Bool.not(Core.idx_eq(n,e1,e2)),h2)),
                      heq => not_idx_eq_neq(n,e1,e2,
                        Lookup.and_right(Core.opt_idx_eq(n,Core.row_super(n,m,e2),Some{d}),
                          Bool.not(Core.idx_eq(n,e1,e2)),h2),heq),
                      x,
                      Candidate.in_head_of(n,size,c,e1,x,
                        Lookup.and_left(Candidate.head_bit(n,size,c,e1,x),
                          Candidate.head_bit(n,size,c,e2,x),hb)),
                      Candidate.in_head_of(n,size,c,e2,x,
                        Lookup.and_right(Candidate.head_bit(n,size,c,e1,x),
                          Candidate.head_bit(n,size,c,e2,x),hb))))))))))

def abstracts_complete_flag(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), +b: Bool, +hb: {Core.row_abstract(n,m,d) == b : Bool},
    abs: Structural.Abstracts(n,Index.At(size),m,Candidate.realize(n,size,c))) ->
    {Checker.abstracts_flag(n,size,m,c,d,Core.row_abstract(n,m,d)) == True{} : Bool}:
  match b:
    case False{}:
      Equal.cong(Bool,Bool,fl => Checker.abstracts_flag(n,size,m,c,d,fl),
        Core.row_abstract(n,m,d),False{},hb)
    case True{}:
      Equal.trans(Bool,
        Checker.abstracts_flag(n,size,m,c,d,Core.row_abstract(n,m,d)),
        Bool.and(Checker.all_q1_obj(n,size,m,c,Checker.Q1AbstractCover{d}),
          Checker.all_q2_decl(n,size,m,c,Checker.Q2AbstractDisjE1{d})),True{},
        Equal.cong(Bool,Bool,fl => Checker.abstracts_flag(n,size,m,c,d,fl),
          Core.row_abstract(n,m,d),True{},hb),
        abstracts_complete_pair(n,size,m,c,d,abs(d,hb)))

# [proof->req~clafer-finite-checker~1]
def check_abstracts_complete(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    abs: Structural.Abstracts(n,Index.At(size),m,Candidate.realize(n,size,c))) ->
    {Checker.check_abstracts(n,size,m,c) == True{} : Bool}:
  all_q3_decl_certify(n,size,m,c,Checker.Q3Abstracts{},d =>
    abstracts_complete_flag(n,size,m,c,d,Core.row_abstract(n,m,d),{==},abs))

# --- 5. Parents ---
def parents_sound_wit(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), +x: Index.At(size),
    wit: Q0ObjWit<n,size,m,c,Checker.Q0HasParent{d,x}>,
    +huniq: {Checker.all_q1_obj(n,size,m,c,Checker.Q1UniqueParent1{d,x}) == True{} : Bool}) ->
    Structural.UniqueParent(n,Index.At(size),Candidate.realize(n,size,c),d,x):
  match wit:
    case Q0ObjWit{p,hp}:
      +p: Index.At(size) = p
      (p,
       (Candidate.in_contains_of(n,size,c,d,p,x,hp),
        p1 => p2 => h1 => h2 => (
          +hq0: {Checker.all_q0_obj(n,size,m,c,Checker.Q0UniqueParent2{d,x,p1}) == True{} : Bool} =
            DecideWF.imp_sound(Candidate.contains_bit(n,size,c,d,p1,x),
              Checker.all_q0_obj(n,size,m,c,Checker.Q0UniqueParent2{d,x,p1}),
              all_q1_obj_at(n,size,m,c,Checker.Q1UniqueParent1{d,x},huniq,p1),
              Candidate.in_contains_to(n,size,c,d,p1,x,h1))
          Core.idx_eq_sound(size,p1,p2,
            DecideWF.imp_sound(Candidate.contains_bit(n,size,c,d,p2,x),
              Core.idx_eq(size,p1,p2),
              all_q0_obj_at(n,size,m,c,Checker.Q0UniqueParent2{d,x,p1},hq0,p2),
              Candidate.in_contains_to(n,size,c,d,p2,x,h2)))
        )))

# [proof->req~clafer-finite-checker~1]
def check_parents_sound(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +hok: {Checker.check_parents(n,size,m,c) == True{} : Bool}) ->
    Structural.Parents(n,Index.At(size),m,Candidate.realize(n,size,c)):
  d => par_d => hpar => x => hdx => (
    +hd: {Checker.parents_opt(n,size,m,c,d,Core.row_parent(n,m,d)) == True{} : Bool} =
      all_q3_decl_at(n,size,m,c,Checker.Q3Parents{},hok,d)
    +hq2: {Checker.all_q2_obj(n,size,m,c,Checker.Q2ParentsX{d}) == True{} : Bool} =
      Equal.trans(Bool,
        Checker.all_q2_obj(n,size,m,c,Checker.Q2ParentsX{d}),
        Checker.parents_opt(n,size,m,c,d,Core.row_parent(n,m,d)),True{},
        Equal.cong(Maybe<&2,Index.At(n)>,Bool,o => Checker.parents_opt(n,size,m,c,d,o),
          Some{par_d},Core.row_parent(n,m,d),
          Equal.sym(Maybe<&2,Index.At(n)>,Core.row_parent(n,m,d),Some{par_d},hpar)),
        hd)
    +hand: {Bool.and(Checker.any_q0_obj(n,size,m,c,Checker.Q0HasParent{d,x}),
        Checker.all_q1_obj(n,size,m,c,Checker.Q1UniqueParent1{d,x})) == True{} : Bool} =
      DecideWF.imp_sound(Candidate.head_bit(n,size,c,d,x),
        Bool.and(Checker.any_q0_obj(n,size,m,c,Checker.Q0HasParent{d,x}),
          Checker.all_q1_obj(n,size,m,c,Checker.Q1UniqueParent1{d,x})),
        all_q2_obj_at(n,size,m,c,Checker.Q2ParentsX{d},hq2,x),
        Candidate.in_head_to(n,size,c,d,x,hdx))
    parents_sound_wit(n,size,m,c,d,x,
      any_q0_obj_witness(n,size,m,c,Checker.Q0HasParent{d,x},
        Lookup.and_left(Checker.any_q0_obj(n,size,m,c,Checker.Q0HasParent{d,x}),
          Checker.all_q1_obj(n,size,m,c,Checker.Q1UniqueParent1{d,x}),hand)),
      Lookup.and_right(Checker.any_q0_obj(n,size,m,c,Checker.Q0HasParent{d,x}),
        Checker.all_q1_obj(n,size,m,c,Checker.Q1UniqueParent1{d,x}),hand))
  )

def parents_complete_up(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), +x: Index.At(size),
    up: Structural.UniqueParent(n,Index.At(size),Candidate.realize(n,size,c),d,x)) ->
    {Bool.and(Checker.any_q0_obj(n,size,m,c,Checker.Q0HasParent{d,x}),
       Checker.all_q1_obj(n,size,m,c,Checker.Q1UniqueParent1{d,x})) == True{} : Bool}:
  match up:
    case (+p,(hcont,uniq)):
      Lookup.and_join(
        Checker.any_q0_obj(n,size,m,c,Checker.Q0HasParent{d,x}),
        Checker.all_q1_obj(n,size,m,c,Checker.Q1UniqueParent1{d,x}),
        any_q0_obj_complete(n,size,m,c,Checker.Q0HasParent{d,x},p,
          Candidate.in_contains_to(n,size,c,d,p,x,hcont)),
        all_q1_obj_certify(n,size,m,c,Checker.Q1UniqueParent1{d,x},p1 =>
          imp_complete(Candidate.contains_bit(n,size,c,d,p1,x),
            Checker.all_q0_obj(n,size,m,c,Checker.Q0UniqueParent2{d,x,p1}),
            hp1 => all_q0_obj_certify(n,size,m,c,Checker.Q0UniqueParent2{d,x,p1},p2 =>
              imp_complete(Candidate.contains_bit(n,size,c,d,p2,x),Core.idx_eq(size,p1,p2),
                hp2 => Core.idx_eq_complete(size,p1,p2,
                  uniq(p1,p2,
                    Candidate.in_contains_of(n,size,c,d,p1,x,hp1),
                    Candidate.in_contains_of(n,size,c,d,p2,x,hp2))))))))

def parents_complete_opt(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), +par_opt: Maybe<&2,Index.At(n)>,
    +hpar: {Core.row_parent(n,m,d) == par_opt : Maybe<&2,Index.At(n)>},
    pars: Structural.Parents(n,Index.At(size),m,Candidate.realize(n,size,c))) ->
    {Checker.parents_opt(n,size,m,c,d,Core.row_parent(n,m,d)) == True{} : Bool}:
  match par_opt:
    case None{}:
      Equal.cong(Maybe<&2,Index.At(n)>,Bool,o => Checker.parents_opt(n,size,m,c,d,o),
        Core.row_parent(n,m,d),None{},hpar)
    case Some{par_d}:
      Equal.trans(Bool,
        Checker.parents_opt(n,size,m,c,d,Core.row_parent(n,m,d)),
        Checker.all_q2_obj(n,size,m,c,Checker.Q2ParentsX{d}),True{},
        Equal.cong(Maybe<&2,Index.At(n)>,Bool,o => Checker.parents_opt(n,size,m,c,d,o),
          Core.row_parent(n,m,d),Some{par_d},hpar),
        all_q2_obj_certify(n,size,m,c,Checker.Q2ParentsX{d},x =>
          imp_complete(Candidate.head_bit(n,size,c,d,x),
            Bool.and(Checker.any_q0_obj(n,size,m,c,Checker.Q0HasParent{d,x}),
              Checker.all_q1_obj(n,size,m,c,Checker.Q1UniqueParent1{d,x})),
            hdx => parents_complete_up(n,size,m,c,d,x,
              pars(d,par_d,hpar,x,Candidate.in_head_of(n,size,c,d,x,hdx))))))

# [proof->req~clafer-finite-checker~1]
def check_parents_complete(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    pars: Structural.Parents(n,Index.At(size),m,Candidate.realize(n,size,c))) ->
    {Checker.check_parents(n,size,m,c) == True{} : Bool}:
  all_q3_decl_certify(n,size,m,c,Checker.Q3Parents{},d =>
    parents_complete_opt(n,size,m,c,d,Core.row_parent(n,m,d),{==},pars))

# --- 6. References ---
def references_sound_wit(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), +x: Index.At(size),
    wit: Q0ObjWit<n,size,m,c,Checker.Q0HasDeref{d,x}>,
    +huniq: {Checker.all_q1_obj(n,size,m,c,Checker.Q1UniqueDeref1{d,x}) == True{} : Bool}) ->
    Structural.UniqueDeref(n,Index.At(size),Candidate.realize(n,size,c),d,x):
  match wit:
    case Q0ObjWit{t,ht}:
      +t: Index.At(size) = t
      (t,
       (Candidate.in_deref_of(n,size,c,d,x,t,ht),
        t1 => t2 => h1 => h2 => (
          +hq0: {Checker.all_q0_obj(n,size,m,c,Checker.Q0UniqueDeref2{d,x,t1}) == True{} : Bool} =
            DecideWF.imp_sound(Candidate.deref_bit(n,size,c,d,x,t1),
              Checker.all_q0_obj(n,size,m,c,Checker.Q0UniqueDeref2{d,x,t1}),
              all_q1_obj_at(n,size,m,c,Checker.Q1UniqueDeref1{d,x},huniq,t1),
              Candidate.in_deref_to(n,size,c,d,x,t1,h1))
          Core.idx_eq_sound(size,t1,t2,
            DecideWF.imp_sound(Candidate.deref_bit(n,size,c,d,x,t2),
              Core.idx_eq(size,t1,t2),
              all_q0_obj_at(n,size,m,c,Checker.Q0UniqueDeref2{d,x,t1},hq0,t2),
              Candidate.in_deref_to(n,size,c,d,x,t2,h2)))
        )))

# [proof->req~clafer-finite-checker~1]
def check_references_sound(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +hok: {Checker.check_references(n,size,m,c) == True{} : Bool}) ->
    Structural.References(n,Index.At(size),m,Candidate.realize(n,size,c)):
  d => tgt_d => htgt => x => hdx => (
    +hd: {Checker.references_opt(n,size,m,c,d,Core.row_target(n,m,d)) == True{} : Bool} =
      all_q3_decl_at(n,size,m,c,Checker.Q3References{},hok,d)
    +hq2: {Checker.all_q2_obj(n,size,m,c,Checker.Q2ReferencesX{d}) == True{} : Bool} =
      Equal.trans(Bool,
        Checker.all_q2_obj(n,size,m,c,Checker.Q2ReferencesX{d}),
        Checker.references_opt(n,size,m,c,d,Core.row_target(n,m,d)),True{},
        Equal.cong(Maybe<&2,Index.At(n)>,Bool,o => Checker.references_opt(n,size,m,c,d,o),
          Some{tgt_d},Core.row_target(n,m,d),
          Equal.sym(Maybe<&2,Index.At(n)>,Core.row_target(n,m,d),Some{tgt_d},htgt)),
        hd)
    +hand: {Bool.and(Checker.any_q0_obj(n,size,m,c,Checker.Q0HasDeref{d,x}),
        Checker.all_q1_obj(n,size,m,c,Checker.Q1UniqueDeref1{d,x})) == True{} : Bool} =
      DecideWF.imp_sound(Candidate.head_bit(n,size,c,d,x),
        Bool.and(Checker.any_q0_obj(n,size,m,c,Checker.Q0HasDeref{d,x}),
          Checker.all_q1_obj(n,size,m,c,Checker.Q1UniqueDeref1{d,x})),
        all_q2_obj_at(n,size,m,c,Checker.Q2ReferencesX{d},hq2,x),
        Candidate.in_head_to(n,size,c,d,x,hdx))
    references_sound_wit(n,size,m,c,d,x,
      any_q0_obj_witness(n,size,m,c,Checker.Q0HasDeref{d,x},
        Lookup.and_left(Checker.any_q0_obj(n,size,m,c,Checker.Q0HasDeref{d,x}),
          Checker.all_q1_obj(n,size,m,c,Checker.Q1UniqueDeref1{d,x}),hand)),
      Lookup.and_right(Checker.any_q0_obj(n,size,m,c,Checker.Q0HasDeref{d,x}),
        Checker.all_q1_obj(n,size,m,c,Checker.Q1UniqueDeref1{d,x}),hand))
  )

def references_complete_ud(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), +x: Index.At(size),
    ud: Structural.UniqueDeref(n,Index.At(size),Candidate.realize(n,size,c),d,x)) ->
    {Bool.and(Checker.any_q0_obj(n,size,m,c,Checker.Q0HasDeref{d,x}),
       Checker.all_q1_obj(n,size,m,c,Checker.Q1UniqueDeref1{d,x})) == True{} : Bool}:
  match ud:
    case (+t,(hder,uniq)):
      Lookup.and_join(
        Checker.any_q0_obj(n,size,m,c,Checker.Q0HasDeref{d,x}),
        Checker.all_q1_obj(n,size,m,c,Checker.Q1UniqueDeref1{d,x}),
        any_q0_obj_complete(n,size,m,c,Checker.Q0HasDeref{d,x},t,
          Candidate.in_deref_to(n,size,c,d,x,t,hder)),
        all_q1_obj_certify(n,size,m,c,Checker.Q1UniqueDeref1{d,x},t1 =>
          imp_complete(Candidate.deref_bit(n,size,c,d,x,t1),
            Checker.all_q0_obj(n,size,m,c,Checker.Q0UniqueDeref2{d,x,t1}),
            ht1 => all_q0_obj_certify(n,size,m,c,Checker.Q0UniqueDeref2{d,x,t1},t2 =>
              imp_complete(Candidate.deref_bit(n,size,c,d,x,t2),Core.idx_eq(size,t1,t2),
                ht2 => Core.idx_eq_complete(size,t1,t2,
                  uniq(t1,t2,
                    Candidate.in_deref_of(n,size,c,d,x,t1,ht1),
                    Candidate.in_deref_of(n,size,c,d,x,t2,ht2))))))))

def references_complete_opt(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), +tgt_opt: Maybe<&2,Index.At(n)>,
    +htgt: {Core.row_target(n,m,d) == tgt_opt : Maybe<&2,Index.At(n)>},
    refs: Structural.References(n,Index.At(size),m,Candidate.realize(n,size,c))) ->
    {Checker.references_opt(n,size,m,c,d,Core.row_target(n,m,d)) == True{} : Bool}:
  match tgt_opt:
    case None{}:
      Equal.cong(Maybe<&2,Index.At(n)>,Bool,o => Checker.references_opt(n,size,m,c,d,o),
        Core.row_target(n,m,d),None{},htgt)
    case Some{tgt_d}:
      Equal.trans(Bool,
        Checker.references_opt(n,size,m,c,d,Core.row_target(n,m,d)),
        Checker.all_q2_obj(n,size,m,c,Checker.Q2ReferencesX{d}),True{},
        Equal.cong(Maybe<&2,Index.At(n)>,Bool,o => Checker.references_opt(n,size,m,c,d,o),
          Core.row_target(n,m,d),Some{tgt_d},htgt),
        all_q2_obj_certify(n,size,m,c,Checker.Q2ReferencesX{d},x =>
          imp_complete(Candidate.head_bit(n,size,c,d,x),
            Bool.and(Checker.any_q0_obj(n,size,m,c,Checker.Q0HasDeref{d,x}),
              Checker.all_q1_obj(n,size,m,c,Checker.Q1UniqueDeref1{d,x})),
            hdx => references_complete_ud(n,size,m,c,d,x,
              refs(d,tgt_d,htgt,x,Candidate.in_head_of(n,size,c,d,x,hdx))))))

# [proof->req~clafer-finite-checker~1]
def check_references_complete(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    refs: Structural.References(n,Index.At(size),m,Candidate.realize(n,size,c))) ->
    {Checker.check_references(n,size,m,c) == True{} : Bool}:
  all_q3_decl_certify(n,size,m,c,Checker.Q3References{},d =>
    references_complete_opt(n,size,m,c,d,Core.row_target(n,m,d),{==},refs))

# --- 7. Keys ---
def is_ref_set_kind(k: Syntax.DeclKind) -> Bool:
  match k:
    case Syntax.Basic{}: False{}
    case Syntax.ReferenceSet{}: True{}
    case Syntax.ReferenceBag{}: False{}

def keys_ref_to_q2(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), +r: FamilyRef.Reference<Index.At(n)>,
    hk: {FamilyRef.kind(Index.At(n),r) == Syntax.ReferenceSet{} : Syntax.DeclKind},
    hok: {Checker.keys_ref(n,size,m,c,d,r) == True{} : Bool}) ->
    {Checker.all_q2_obj(n,size,m,c,Checker.Q2KeyX{d}) == True{} : Bool}:
  match r:
    case FamilyRef.Basic{}:
      Index.absurd({Checker.all_q2_obj(n,size,m,c,Checker.Q2KeyX{d}) == True{} : Bool},
        Logic.false_true(Equal.cong(Syntax.DeclKind,Bool,is_ref_set_kind,
          Syntax.Basic{},Syntax.ReferenceSet{},hk)))
    case FamilyRef.Bag{tgt}:
      Index.absurd({Checker.all_q2_obj(n,size,m,c,Checker.Q2KeyX{d}) == True{} : Bool},
        Logic.false_true(Equal.cong(Syntax.DeclKind,Bool,is_ref_set_kind,
          Syntax.ReferenceBag{},Syntax.ReferenceSet{},hk)))
    case FamilyRef.Set{tgt}: hok

def keys_sound_refute_par(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), +x: Index.At(size), +y: Index.At(size),
    hf: {Checker.any_q0_obj(n,size,m,c,Checker.Q0SameParent{d,x,y}) == False{} : Bool},
    sp: Structural.SameParent<n,Index.At(size),Candidate.realize(n,size,c),d,x,y>) -> Empty:
  match sp:
    case Structural.SameParent{p,hpx,hpy}:
      any_q0_obj_false_at(n,size,m,c,Checker.Q0SameParent{d,x,y},hf,p,
        Lookup.and_join(Candidate.contains_bit(n,size,c,d,p,x),Candidate.contains_bit(n,size,c,d,p,y),
          Candidate.in_contains_to(n,size,c,d,p,x,hpx),
          Candidate.in_contains_to(n,size,c,d,p,y,hpy)))

def keys_sound_refute_der(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), +x: Index.At(size), +y: Index.At(size),
    hf: {Checker.any_q0_obj(n,size,m,c,Checker.Q0SameDeref{d,x,y}) == False{} : Bool},
    sd: Structural.SameDeref<n,Index.At(size),Candidate.realize(n,size,c),d,x,y>) -> Empty:
  match sd:
    case Structural.SameDeref{t,hxt,hyt}:
      any_q0_obj_false_at(n,size,m,c,Checker.Q0SameDeref{d,x,y},hf,t,
        Lookup.and_join(Candidate.deref_bit(n,size,c,d,x,t),Candidate.deref_bit(n,size,c,d,y,t),
          Candidate.in_deref_to(n,size,c,d,x,t,hxt),
          Candidate.in_deref_to(n,size,c,d,y,t,hyt)))

def keys_sound_select(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), +x: Index.At(size), +y: Index.At(size),
    +b_par: Bool, hb_par: {Checker.any_q0_obj(n,size,m,c,Checker.Q0SameParent{d,x,y}) == b_par : Bool},
    +b_der: Bool, hb_der: {Checker.any_q0_obj(n,size,m,c,Checker.Q0SameDeref{d,x,y}) == b_der : Bool},
    hdy: {Candidate.head_bit(n,size,c,d,y) == True{} : Bool},
    himp: {Checker.eval_q1_obj(n,size,m,c,Checker.Q1KeyY{d,x},y) == True{} : Bool},
    sel: Choice.Select(
      Structural.SameParent<n,Index.At(size),Candidate.realize(n,size,c),d,x,y>,
      Structural.SameDeref<n,Index.At(size),Candidate.realize(n,size,c),d,x,y>)) ->
    {x == y : Index.At(size)}:
  match b_par:
    case False{}:
      Index.absurd({x == y : Index.At(size)},
        keys_sound_refute_par(n,size,m,c,d,x,y,hb_par,sel(Index.ZeroIndex{})))
    case True{}:
      match b_der:
        case False{}:
          Index.absurd({x == y : Index.At(size)},
            keys_sound_refute_der(n,size,m,c,d,x,y,hb_der,sel(Index.NextIndex{Index.ZeroIndex{}})))
        case True{}:
          Core.idx_eq_sound(size,x,y,
            DecideWF.imp_sound(
              Bool.and(Candidate.head_bit(n,size,c,d,y),
                Bool.and(Checker.any_q0_obj(n,size,m,c,Checker.Q0SameParent{d,x,y}),
                  Checker.any_q0_obj(n,size,m,c,Checker.Q0SameDeref{d,x,y}))),
              Core.idx_eq(size,x,y),himp,
              Lookup.and_join(Candidate.head_bit(n,size,c,d,y),
                Bool.and(Checker.any_q0_obj(n,size,m,c,Checker.Q0SameParent{d,x,y}),
                  Checker.any_q0_obj(n,size,m,c,Checker.Q0SameDeref{d,x,y})),
                hdy,
                Lookup.and_join(Checker.any_q0_obj(n,size,m,c,Checker.Q0SameParent{d,x,y}),
                  Checker.any_q0_obj(n,size,m,c,Checker.Q0SameDeref{d,x,y}),
                  hb_par,hb_der))))

def keys_sound_ant(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), +x: Index.At(size), +y: Index.At(size),
    +hq2: {Checker.all_q2_obj(n,size,m,c,Checker.Q2KeyX{d}) == True{} : Bool},
    ant: Structural.KeyAntecedent(n,Index.At(size),Candidate.realize(n,size,c),d,x,y)) ->
    {x == y : Index.At(size)}:
  match ant:
    case (hmx,(hmy,sel)):
      +hq1: {Checker.all_q1_obj(n,size,m,c,Checker.Q1KeyY{d,x}) == True{} : Bool} =
        DecideWF.imp_sound(Candidate.head_bit(n,size,c,d,x),
          Checker.all_q1_obj(n,size,m,c,Checker.Q1KeyY{d,x}),
          all_q2_obj_at(n,size,m,c,Checker.Q2KeyX{d},hq2,x),
          Candidate.in_head_to(n,size,c,d,x,hmx))
      keys_sound_select(n,size,m,c,d,x,y,
        Checker.any_q0_obj(n,size,m,c,Checker.Q0SameParent{d,x,y}),{==},
        Checker.any_q0_obj(n,size,m,c,Checker.Q0SameDeref{d,x,y}),{==},
        Candidate.in_head_to(n,size,c,d,y,hmy),
        all_q1_obj_at(n,size,m,c,Checker.Q1KeyY{d,x},hq1,y),sel)

# [proof->req~clafer-finite-checker~1]
def check_keys_sound(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +hok: {Checker.check_keys(n,size,m,c) == True{} : Bool}) ->
    Structural.Keys(n,Index.At(size),m,Candidate.realize(n,size,c)):
  d => hk => x => y => ant =>
    keys_sound_ant(n,size,m,c,d,x,y,
      keys_ref_to_q2(n,size,m,c,d,Core.row_ref(n,m,d),hk,
        all_q3_decl_at(n,size,m,c,Checker.Q3Keys{},hok,d)),
      ant)

def keys_complete_wits(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n),
    +hk: {FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d)) == Syntax.ReferenceSet{} : Syntax.DeclKind},
    +x: Index.At(size), +y: Index.At(size),
    +hx: {Candidate.head_bit(n,size,c,d,x) == True{} : Bool},
    +hy: {Candidate.head_bit(n,size,c,d,y) == True{} : Bool},
    wp: Q0ObjWit<n,size,m,c,Checker.Q0SameParent{d,x,y}>,
    wt: Q0ObjWit<n,size,m,c,Checker.Q0SameDeref{d,x,y}>,
    keys: Structural.Keys(n,Index.At(size),m,Candidate.realize(n,size,c))) ->
    {Core.idx_eq(size,x,y) == True{} : Bool}:
  match wp:
    case Q0ObjWit{p,hp}:
      match wt:
        case Q0ObjWit{t,ht}:
          +p: Index.At(size) = p
          +t: Index.At(size) = t
          +hp: {Checker.eval_q0_obj(n,size,m,c,Checker.Q0SameParent{d,x,y},p) == True{} : Bool} = hp
          +ht: {Checker.eval_q0_obj(n,size,m,c,Checker.Q0SameDeref{d,x,y},t) == True{} : Bool} = ht
          Core.idx_eq_complete(size,x,y,
            Structural.keys_apply(n,Index.At(size),m,Candidate.realize(n,size,c),keys,d,hk,p,t,x,y,
              Candidate.in_head_of(n,size,c,d,x,hx),
              Candidate.in_head_of(n,size,c,d,y,hy),
              Candidate.in_contains_of(n,size,c,d,p,x,
                Lookup.and_left(Candidate.contains_bit(n,size,c,d,p,x),
                  Candidate.contains_bit(n,size,c,d,p,y),hp)),
              Candidate.in_deref_of(n,size,c,d,x,t,
                Lookup.and_left(Candidate.deref_bit(n,size,c,d,x,t),
                  Candidate.deref_bit(n,size,c,d,y,t),ht)),
              Candidate.in_contains_of(n,size,c,d,p,y,
                Lookup.and_right(Candidate.contains_bit(n,size,c,d,p,x),
                  Candidate.contains_bit(n,size,c,d,p,y),hp)),
              Candidate.in_deref_of(n,size,c,d,y,t,
                Lookup.and_right(Candidate.deref_bit(n,size,c,d,x,t),
                  Candidate.deref_bit(n,size,c,d,y,t),ht))))

def keys_complete_ref(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), +r: FamilyRef.Reference<Index.At(n)>,
    +hr: {Core.row_ref(n,m,d) == r : FamilyRef.Reference<Index.At(n)>},
    keys: Structural.Keys(n,Index.At(size),m,Candidate.realize(n,size,c))) ->
    {Checker.keys_ref(n,size,m,c,d,Core.row_ref(n,m,d)) == True{} : Bool}:
  match r:
    case FamilyRef.Basic{}:
      Equal.cong(FamilyRef.Reference<Index.At(n)>,Bool,z => Checker.keys_ref(n,size,m,c,d,z),
        Core.row_ref(n,m,d),FamilyRef.Basic{},hr)
    case FamilyRef.Bag{tgt}:
      Equal.cong(FamilyRef.Reference<Index.At(n)>,Bool,z => Checker.keys_ref(n,size,m,c,d,z),
        Core.row_ref(n,m,d),FamilyRef.Bag{tgt},hr)
    case FamilyRef.Set{tgt}:
      +hk: {FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d)) == Syntax.ReferenceSet{} : Syntax.DeclKind} =
        Equal.cong(FamilyRef.Reference<Index.At(n)>,Syntax.DeclKind,
          FamilyRef.kind(Index.At(n)),Core.row_ref(n,m,d),FamilyRef.Set{tgt},hr)
      Equal.trans(Bool,
        Checker.keys_ref(n,size,m,c,d,Core.row_ref(n,m,d)),
        Checker.all_q2_obj(n,size,m,c,Checker.Q2KeyX{d}),True{},
        Equal.cong(FamilyRef.Reference<Index.At(n)>,Bool,z => Checker.keys_ref(n,size,m,c,d,z),
          Core.row_ref(n,m,d),FamilyRef.Set{tgt},hr),
        all_q2_obj_certify(n,size,m,c,Checker.Q2KeyX{d},x =>
          imp_complete(Candidate.head_bit(n,size,c,d,x),
            Checker.all_q1_obj(n,size,m,c,Checker.Q1KeyY{d,x}),
            hx => all_q1_obj_certify(n,size,m,c,Checker.Q1KeyY{d,x},y =>
              imp_complete(
                Bool.and(Candidate.head_bit(n,size,c,d,y),
                  Bool.and(Checker.any_q0_obj(n,size,m,c,Checker.Q0SameParent{d,x,y}),
                    Checker.any_q0_obj(n,size,m,c,Checker.Q0SameDeref{d,x,y}))),
                Core.idx_eq(size,x,y),
                hand => (
                  +hy: {Candidate.head_bit(n,size,c,d,y) == True{} : Bool} =
                    Lookup.and_left(Candidate.head_bit(n,size,c,d,y),
                      Bool.and(Checker.any_q0_obj(n,size,m,c,Checker.Q0SameParent{d,x,y}),
                        Checker.any_q0_obj(n,size,m,c,Checker.Q0SameDeref{d,x,y})),hand)
                  +hpd: {Bool.and(Checker.any_q0_obj(n,size,m,c,Checker.Q0SameParent{d,x,y}),
                      Checker.any_q0_obj(n,size,m,c,Checker.Q0SameDeref{d,x,y})) == True{} : Bool} =
                    Lookup.and_right(Candidate.head_bit(n,size,c,d,y),
                      Bool.and(Checker.any_q0_obj(n,size,m,c,Checker.Q0SameParent{d,x,y}),
                        Checker.any_q0_obj(n,size,m,c,Checker.Q0SameDeref{d,x,y})),hand)
                  keys_complete_wits(n,size,m,c,d,hk,x,y,hx,hy,
                    any_q0_obj_witness(n,size,m,c,Checker.Q0SameParent{d,x,y},
                      Lookup.and_left(Checker.any_q0_obj(n,size,m,c,Checker.Q0SameParent{d,x,y}),
                        Checker.any_q0_obj(n,size,m,c,Checker.Q0SameDeref{d,x,y}),hpd)),
                    any_q0_obj_witness(n,size,m,c,Checker.Q0SameDeref{d,x,y},
                      Lookup.and_right(Checker.any_q0_obj(n,size,m,c,Checker.Q0SameParent{d,x,y}),
                        Checker.any_q0_obj(n,size,m,c,Checker.Q0SameDeref{d,x,y}),hpd)),
                    keys)
                ))))))

# [proof->req~clafer-finite-checker~1]
def check_keys_complete(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    keys: Structural.Keys(n,Index.At(size),m,Candidate.realize(n,size,c))) ->
    {Checker.check_keys(n,size,m,c) == True{} : Bool}:
  all_q3_decl_certify(n,size,m,c,Checker.Q3Keys{},d =>
    keys_complete_ref(n,size,m,c,d,Core.row_ref(n,m,d),{==},keys))

# --- 8. Multiplicities ---
# [proof->req~clafer-finite-checker~1]
def check_multiplicities_sound(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +hok: {Checker.check_multiplicities(n,size,m,c) == True{} : Bool}) ->
    Structural.Multiplicities(n,Index.At(size),m,Candidate.realize(n,size,c)):
  d => par_d => hpar => p => hp_mem => (
    +hd: {Checker.mult_opt(n,size,m,c,d,Core.row_parent(n,m,d)) == True{} : Bool} =
      all_q3_decl_at(n,size,m,c,Checker.Q3Multiplicities{},hok,d)
    +hq0: {Checker.all_q0_obj(n,size,m,c,Checker.Q0Mult{d,par_d}) == True{} : Bool} =
      Equal.trans(Bool,
        Checker.all_q0_obj(n,size,m,c,Checker.Q0Mult{d,par_d}),
        Checker.mult_opt(n,size,m,c,d,Core.row_parent(n,m,d)),True{},
        Equal.cong(Maybe<&2,Index.At(n)>,Bool,o => Checker.mult_opt(n,size,m,c,d,o),
          Some{par_d},Core.row_parent(n,m,d),
          Equal.sym(Maybe<&2,Index.At(n)>,Core.row_parent(n,m,d),Some{par_d},hpar)),
        hd)
    +hcr: {Count.count_in_range_bool(Core.row_mult(n,m,d),Count.contains_count(n,size,c,d,p)) == True{} : Bool} =
      DecideWF.imp_sound(Candidate.head_bit(n,size,c,par_d,p),
        Count.count_in_range_bool(Core.row_mult(n,m,d),Count.contains_count(n,size,c,d,p)),
        all_q0_obj_at(n,size,m,c,Checker.Q0Mult{d,par_d},hq0,p),
        Candidate.in_head_to(n,size,c,par_d,p,hp_mem))
    Count.contains_fiber_in_range_of(n,size,c,d,p,Core.row_mult(n,m,d),
      Count.count_in_range_sound(Core.row_mult(n,m,d),Count.contains_count(n,size,c,d,p),hcr))
  )

def mult_complete_opt(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), +par_opt: Maybe<&2,Index.At(n)>,
    +hpar: {Core.row_parent(n,m,d) == par_opt : Maybe<&2,Index.At(n)>},
    mults: Structural.Multiplicities(n,Index.At(size),m,Candidate.realize(n,size,c))) ->
    {Checker.mult_opt(n,size,m,c,d,Core.row_parent(n,m,d)) == True{} : Bool}:
  match par_opt:
    case None{}:
      Equal.cong(Maybe<&2,Index.At(n)>,Bool,o => Checker.mult_opt(n,size,m,c,d,o),
        Core.row_parent(n,m,d),None{},hpar)
    case Some{par_d}:
      Equal.trans(Bool,
        Checker.mult_opt(n,size,m,c,d,Core.row_parent(n,m,d)),
        Checker.all_q0_obj(n,size,m,c,Checker.Q0Mult{d,par_d}),True{},
        Equal.cong(Maybe<&2,Index.At(n)>,Bool,o => Checker.mult_opt(n,size,m,c,d,o),
          Core.row_parent(n,m,d),Some{par_d},hpar),
        all_q0_obj_certify(n,size,m,c,Checker.Q0Mult{d,par_d},p =>
          imp_complete(Candidate.head_bit(n,size,c,par_d,p),
            Count.count_in_range_bool(Core.row_mult(n,m,d),Count.contains_count(n,size,c,d,p)),
            hp => Count.count_in_range_complete(Core.row_mult(n,m,d),Count.contains_count(n,size,c,d,p),
              Count.contains_fiber_in_range_to(n,size,c,d,p,Core.row_mult(n,m,d),
                mults(d,par_d,hpar,p,Candidate.in_head_of(n,size,c,par_d,p,hp)))))))

# [proof->req~clafer-finite-checker~1]
def check_multiplicities_complete(+n: Nat, +size: Nat, +m: Core.Core<n>,
    +c: Candidate.Candidate<n,size>,
    mults: Structural.Multiplicities(n,Index.At(size),m,Candidate.realize(n,size,c))) ->
    {Checker.check_multiplicities(n,size,m,c) == True{} : Bool}:
  all_q3_decl_certify(n,size,m,c,Checker.Q3Multiplicities{},d =>
    mult_complete_opt(n,size,m,c,d,Core.row_parent(n,m,d),{==},mults))

# --- 9. Groups ---
# [proof->req~clafer-finite-checker~1]
def check_groups_sound(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +hok: {Checker.check_groups(n,size,m,c) == True{} : Bool}) ->
    Structural.Groups(n,Index.At(size),m,Candidate.realize(n,size,c)):
  d => hconc => p => hp_mem => (
    +hd: {Checker.groups_flag(n,size,m,c,d,Core.row_abstract(n,m,d)) == True{} : Bool} =
      all_q3_decl_at(n,size,m,c,Checker.Q3Groups{},hok,d)
    +hq0: {Checker.all_q0_obj(n,size,m,c,Checker.Q0Group{d}) == True{} : Bool} =
      Equal.trans(Bool,
        Checker.all_q0_obj(n,size,m,c,Checker.Q0Group{d}),
        Checker.groups_flag(n,size,m,c,d,Core.row_abstract(n,m,d)),True{},
        Equal.cong(Bool,Bool,b => Checker.groups_flag(n,size,m,c,d,b),
          False{},Core.row_abstract(n,m,d),
          Equal.sym(Bool,Core.row_abstract(n,m,d),False{},hconc)),
        hd)
    +hcr: {Count.count_in_range_bool(Core.group_at(n,m,d),Count.child_count(n,size,m,c,d,p)) == True{} : Bool} =
      DecideWF.imp_sound(Candidate.head_bit(n,size,c,d,p),
        Count.count_in_range_bool(Core.group_at(n,m,d),Count.child_count(n,size,m,c,d,p)),
        all_q0_obj_at(n,size,m,c,Checker.Q0Group{d},hq0,p),
        Candidate.in_head_to(n,size,c,d,p,hp_mem))
    Count.child_fiber_in_range_of(n,size,m,c,d,p,Core.group_at(n,m,d),
      Count.count_in_range_sound(Core.group_at(n,m,d),Count.child_count(n,size,m,c,d,p),hcr))
  )

def groups_complete_flag(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), +b: Bool, +hb: {Core.row_abstract(n,m,d) == b : Bool},
    grps: Structural.Groups(n,Index.At(size),m,Candidate.realize(n,size,c))) ->
    {Checker.groups_flag(n,size,m,c,d,Core.row_abstract(n,m,d)) == True{} : Bool}:
  match b:
    case True{}:
      Equal.cong(Bool,Bool,fl => Checker.groups_flag(n,size,m,c,d,fl),
        Core.row_abstract(n,m,d),True{},hb)
    case False{}:
      Equal.trans(Bool,
        Checker.groups_flag(n,size,m,c,d,Core.row_abstract(n,m,d)),
        Checker.all_q0_obj(n,size,m,c,Checker.Q0Group{d}),True{},
        Equal.cong(Bool,Bool,fl => Checker.groups_flag(n,size,m,c,d,fl),
          Core.row_abstract(n,m,d),False{},hb),
        all_q0_obj_certify(n,size,m,c,Checker.Q0Group{d},p =>
          imp_complete(Candidate.head_bit(n,size,c,d,p),
            Count.count_in_range_bool(Core.group_at(n,m,d),Count.child_count(n,size,m,c,d,p)),
            hp => Count.count_in_range_complete(Core.group_at(n,m,d),Count.child_count(n,size,m,c,d,p),
              Count.child_fiber_in_range_to(n,size,m,c,d,p,Core.group_at(n,m,d),
                grps(d,hb,p,Candidate.in_head_of(n,size,c,d,p,hp)))))))

# [proof->req~clafer-finite-checker~1]
def check_groups_complete(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    grps: Structural.Groups(n,Index.At(size),m,Candidate.realize(n,size,c))) ->
    {Checker.check_groups(n,size,m,c) == True{} : Bool}:
  all_q3_decl_certify(n,size,m,c,Checker.Q3Groups{},d =>
    groups_complete_flag(n,size,m,c,d,Core.row_abstract(n,m,d),{==},grps))

# --- 10. DeclarationDisjoint ---
def decl_disj_sound_or2(+n: Nat, +m: Core.Core<n>, +d: Index.At(n), +e: Index.At(n),
    sp: Either<&2,&2,{Core.decide_ancestor(n,m,d,e) == True{} : Bool},
      {Core.decide_ancestor(n,m,e,d) == True{} : Bool}>) ->
    Either<&2,&2,Core.Ancestor<n,m,d,e>,Core.Ancestor<n,m,e,d>>:
  match sp:
    case Inl{hde}: Inl{Core.ancestor_decide_sound(n,m,d,e,hde)}
    case Inr{hed}: Inr{Core.ancestor_decide_sound(n,m,e,d,hed)}

def decl_disj_sound_step(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), +e: Index.At(n), +x: Index.At(size),
    hdx: {Candidate.head_bit(n,size,c,d,x) == True{} : Bool},
    hex: {Candidate.head_bit(n,size,c,e,x) == True{} : Bool},
    sp: Either<&2,&2,
      {Bool.or(Core.decide_ancestor(n,m,d,e),Core.decide_ancestor(n,m,e,d)) == True{} : Bool},
      {Checker.all_q0_obj(n,size,m,c,Checker.Q0DisjPair{d,e}) == True{} : Bool}>) ->
    Either<&2,&2,Core.Ancestor<n,m,d,e>,Core.Ancestor<n,m,e,d>>:
  match sp:
    case Inl{hanc}:
      decl_disj_sound_or2(n,m,d,e,
        or_split(Core.decide_ancestor(n,m,d,e),Core.decide_ancestor(n,m,e,d),hanc))
    case Inr{hdisj}:
      Index.absurd(Either<&2,&2,Core.Ancestor<n,m,d,e>,Core.Ancestor<n,m,e,d>>,
        not_sound(Bool.and(Candidate.head_bit(n,size,c,d,x),Candidate.head_bit(n,size,c,e,x)),
          all_q0_obj_at(n,size,m,c,Checker.Q0DisjPair{d,e},hdisj,x),
          Lookup.and_join(Candidate.head_bit(n,size,c,d,x),Candidate.head_bit(n,size,c,e,x),hdx,hex)))

# [proof->req~clafer-finite-checker~1]
def check_declaration_disjoint_sound(+n: Nat, +size: Nat, +m: Core.Core<n>,
    +c: Candidate.Candidate<n,size>,
    +hok: {Checker.check_declaration_disjoint(n,size,m,c) == True{} : Bool}) ->
    Structural.DeclarationDisjoint(n,Index.At(size),m,Candidate.realize(n,size,c)):
  d => e => x => hdx => hex => (
    +hd: {Checker.all_q1_decl(n,size,m,c,Checker.Q1DeclDisjE{d}) == True{} : Bool} =
      all_q3_decl_at(n,size,m,c,Checker.Q3DeclDisjoint{},hok,d)
    +he: {Checker.eval_q1_decl(n,size,m,c,Checker.Q1DeclDisjE{d},e) == True{} : Bool} =
      all_q1_decl_at(n,size,m,c,Checker.Q1DeclDisjE{d},hd,e)
    decl_disj_sound_step(n,size,m,c,d,e,x,
      Candidate.in_head_to(n,size,c,d,x,hdx),
      Candidate.in_head_to(n,size,c,e,x,hex),
      or_split(Bool.or(Core.decide_ancestor(n,m,d,e),Core.decide_ancestor(n,m,e,d)),
        Checker.all_q0_obj(n,size,m,c,Checker.Q0DisjPair{d,e}),he))
  )

def decl_disj_complete_cmp(+n: Nat, +m: Core.Core<n>, +d: Index.At(n), +e: Index.At(n),
    hf_de: {Core.decide_ancestor(n,m,d,e) == False{} : Bool},
    hf_ed: {Core.decide_ancestor(n,m,e,d) == False{} : Bool},
    cmp: Either<&2,&2,Core.Ancestor<n,m,d,e>,Core.Ancestor<n,m,e,d>>) -> Empty:
  match cmp:
    case Inl{hde}:
      false_absurd(Core.decide_ancestor(n,m,d,e),hf_de,Core.ancestor_decide_complete(n,m,d,e,hde))
    case Inr{hed}:
      false_absurd(Core.decide_ancestor(n,m,e,d),hf_ed,Core.ancestor_decide_complete(n,m,e,d,hed))

def decl_disj_complete_step(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), +e: Index.At(n),
    +bde: Bool, +hde: {Core.decide_ancestor(n,m,d,e) == bde : Bool},
    +bed: Bool, +hed: {Core.decide_ancestor(n,m,e,d) == bed : Bool},
    dd: Structural.DeclarationDisjoint(n,Index.At(size),m,Candidate.realize(n,size,c))) ->
    {Checker.eval_q1_decl(n,size,m,c,Checker.Q1DeclDisjE{d},e) == True{} : Bool}:
  match bde:
    case True{}:
      Core.or_left_true(Bool.or(Core.decide_ancestor(n,m,d,e),Core.decide_ancestor(n,m,e,d)),
        Checker.all_q0_obj(n,size,m,c,Checker.Q0DisjPair{d,e}),
        Core.or_left_true(Core.decide_ancestor(n,m,d,e),Core.decide_ancestor(n,m,e,d),hde))
    case False{}:
      match bed:
        case True{}:
          Core.or_left_true(Bool.or(Core.decide_ancestor(n,m,d,e),Core.decide_ancestor(n,m,e,d)),
            Checker.all_q0_obj(n,size,m,c,Checker.Q0DisjPair{d,e}),
            Core.or_right_true(Core.decide_ancestor(n,m,d,e),Core.decide_ancestor(n,m,e,d),hed))
        case False{}:
          Core.or_right_true(Bool.or(Core.decide_ancestor(n,m,d,e),Core.decide_ancestor(n,m,e,d)),
            Checker.all_q0_obj(n,size,m,c,Checker.Q0DisjPair{d,e}),
            all_q0_obj_certify(n,size,m,c,Checker.Q0DisjPair{d,e},x =>
              not_complete(Bool.and(Candidate.head_bit(n,size,c,d,x),Candidate.head_bit(n,size,c,e,x)),
                hb => decl_disj_complete_cmp(n,m,d,e,hde,hed,
                  dd(d,e,x,
                    Candidate.in_head_of(n,size,c,d,x,
                      Lookup.and_left(Candidate.head_bit(n,size,c,d,x),
                        Candidate.head_bit(n,size,c,e,x),hb)),
                    Candidate.in_head_of(n,size,c,e,x,
                      Lookup.and_right(Candidate.head_bit(n,size,c,d,x),
                        Candidate.head_bit(n,size,c,e,x),hb)))))))

# [proof->req~clafer-finite-checker~1]
def check_declaration_disjoint_complete(+n: Nat, +size: Nat, +m: Core.Core<n>,
    +c: Candidate.Candidate<n,size>,
    dd: Structural.DeclarationDisjoint(n,Index.At(size),m,Candidate.realize(n,size,c))) ->
    {Checker.check_declaration_disjoint(n,size,m,c) == True{} : Bool}:
  all_q3_decl_certify(n,size,m,c,Checker.Q3DeclDisjoint{},d =>
    all_q1_decl_certify(n,size,m,c,Checker.Q1DeclDisjE{d},e =>
      decl_disj_complete_step(n,size,m,c,d,e,
        Core.decide_ancestor(n,m,d,e),{==},
        Core.decide_ancestor(n,m,e,d),{==},dd)))

# ============================================================================
# Section 3: Main Checker Soundness, Completeness & Malformed Rejection
# ============================================================================

# [proof->req~clafer-finite-checker~1]
def checks_sound(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +hok: {Checker.check_occ(n,size,m,c) == True{} : Bool}) ->
    Structural.StructuralSatisfies<n,Index.At(size),m,Candidate.realize(n,size,c)>:
  +b1: Bool = Checker.check_typed(n,size,m,c)
  +b2: Bool = Checker.check_rooted(n,size,m,c)
  +b3: Bool = Checker.check_inherits(n,size,m,c)
  +b4: Bool = Checker.check_abstracts(n,size,m,c)
  +b5: Bool = Checker.check_parents(n,size,m,c)
  +b6: Bool = Checker.check_references(n,size,m,c)
  +b7: Bool = Checker.check_keys(n,size,m,c)
  +b8: Bool = Checker.check_multiplicities(n,size,m,c)
  +b9: Bool = Checker.check_groups(n,size,m,c)
  +b10: Bool = Checker.check_declaration_disjoint(n,size,m,c)
  +r9: Bool = Bool.and(b9,b10)
  +r8: Bool = Bool.and(b8,r9)
  +r7: Bool = Bool.and(b7,r8)
  +r6: Bool = Bool.and(b6,r7)
  +r5: Bool = Bool.and(b5,r6)
  +r4: Bool = Bool.and(b4,r5)
  +r3: Bool = Bool.and(b3,r4)
  +r2: Bool = Bool.and(b2,r3)
  +h1: {b1 == True{} : Bool} = Lookup.and_left(b1,r2,hok)
  +t2: {r2 == True{} : Bool} = Lookup.and_right(b1,r2,hok)
  +h2: {b2 == True{} : Bool} = Lookup.and_left(b2,r3,t2)
  +t3: {r3 == True{} : Bool} = Lookup.and_right(b2,r3,t2)
  +h3: {b3 == True{} : Bool} = Lookup.and_left(b3,r4,t3)
  +t4: {r4 == True{} : Bool} = Lookup.and_right(b3,r4,t3)
  +h4: {b4 == True{} : Bool} = Lookup.and_left(b4,r5,t4)
  +t5: {r5 == True{} : Bool} = Lookup.and_right(b4,r5,t4)
  +h5: {b5 == True{} : Bool} = Lookup.and_left(b5,r6,t5)
  +t6: {r6 == True{} : Bool} = Lookup.and_right(b5,r6,t5)
  +h6: {b6 == True{} : Bool} = Lookup.and_left(b6,r7,t6)
  +t7: {r7 == True{} : Bool} = Lookup.and_right(b6,r7,t6)
  +h7: {b7 == True{} : Bool} = Lookup.and_left(b7,r8,t7)
  +t8: {r8 == True{} : Bool} = Lookup.and_right(b7,r8,t7)
  +h8: {b8 == True{} : Bool} = Lookup.and_left(b8,r9,t8)
  +t9: {r9 == True{} : Bool} = Lookup.and_right(b8,r9,t8)
  +h9: {b9 == True{} : Bool} = Lookup.and_left(b9,b10,t9)
  +h10: {b10 == True{} : Bool} = Lookup.and_right(b9,b10,t9)
  Structural.StructuralSatisfies{
    check_typed_sound(n,size,m,c,h1),
    check_rooted_sound(n,size,m,c,h2),
    check_inherits_sound(n,size,m,c,h3),
    check_abstracts_sound(n,size,m,c,h4),
    check_parents_sound(n,size,m,c,h5),
    check_references_sound(n,size,m,c,h6),
    check_keys_sound(n,size,m,c,h7),
    check_multiplicities_sound(n,size,m,c,h8),
    check_groups_sound(n,size,m,c,h9),
    check_declaration_disjoint_sound(n,size,m,c,h10)
  }

# [proof->req~clafer-finite-checker~1]
def checks_complete(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    sat: Structural.StructuralSatisfies<n,Index.At(size),m,Candidate.realize(n,size,c)>) ->
    {Checker.check_occ(n,size,m,c) == True{} : Bool}:
  Structural.with_structural_satisfies(n,Index.At(size),m,Candidate.realize(n,size,c),
    {Checker.check_occ(n,size,m,c) == True{} : Bool},sat,
    ty => ro => inh => abs_c => pa => re => ke => mu => gr => dd => (
      +b1: Bool = Checker.check_typed(n,size,m,c)
      +b2: Bool = Checker.check_rooted(n,size,m,c)
      +b3: Bool = Checker.check_inherits(n,size,m,c)
      +b4: Bool = Checker.check_abstracts(n,size,m,c)
      +b5: Bool = Checker.check_parents(n,size,m,c)
      +b6: Bool = Checker.check_references(n,size,m,c)
      +b7: Bool = Checker.check_keys(n,size,m,c)
      +b8: Bool = Checker.check_multiplicities(n,size,m,c)
      +b9: Bool = Checker.check_groups(n,size,m,c)
      +b10: Bool = Checker.check_declaration_disjoint(n,size,m,c)
      +j9: {Bool.and(b9,b10) == True{} : Bool} =
        Lookup.and_join(b9,b10,check_groups_complete(n,size,m,c,gr),
          check_declaration_disjoint_complete(n,size,m,c,dd))
      +j8: {Bool.and(b8,Bool.and(b9,b10)) == True{} : Bool} =
        Lookup.and_join(b8,Bool.and(b9,b10),check_multiplicities_complete(n,size,m,c,mu),j9)
      +j7: {Bool.and(b7,Bool.and(b8,Bool.and(b9,b10))) == True{} : Bool} =
        Lookup.and_join(b7,Bool.and(b8,Bool.and(b9,b10)),check_keys_complete(n,size,m,c,ke),j8)
      +j6: {Bool.and(b6,Bool.and(b7,Bool.and(b8,Bool.and(b9,b10)))) == True{} : Bool} =
        Lookup.and_join(b6,Bool.and(b7,Bool.and(b8,Bool.and(b9,b10))),
          check_references_complete(n,size,m,c,re),j7)
      +j5: {Bool.and(b5,Bool.and(b6,Bool.and(b7,Bool.and(b8,Bool.and(b9,b10))))) == True{} : Bool} =
        Lookup.and_join(b5,Bool.and(b6,Bool.and(b7,Bool.and(b8,Bool.and(b9,b10)))),
          check_parents_complete(n,size,m,c,pa),j6)
      +j4: {Bool.and(b4,Bool.and(b5,Bool.and(b6,Bool.and(b7,Bool.and(b8,Bool.and(b9,b10)))))) == True{} : Bool} =
        Lookup.and_join(b4,Bool.and(b5,Bool.and(b6,Bool.and(b7,Bool.and(b8,Bool.and(b9,b10))))),
          check_abstracts_complete(n,size,m,c,abs_c),j5)
      +j3: {Bool.and(b3,Bool.and(b4,Bool.and(b5,Bool.and(b6,Bool.and(b7,Bool.and(b8,Bool.and(b9,b10))))))) == True{} : Bool} =
        Lookup.and_join(b3,Bool.and(b4,Bool.and(b5,Bool.and(b6,Bool.and(b7,Bool.and(b8,Bool.and(b9,b10)))))),
          check_inherits_complete(n,size,m,c,inh),j4)
      +j2: {Bool.and(b2,Bool.and(b3,Bool.and(b4,Bool.and(b5,Bool.and(b6,Bool.and(b7,Bool.and(b8,Bool.and(b9,b10)))))))) == True{} : Bool} =
        Lookup.and_join(b2,Bool.and(b3,Bool.and(b4,Bool.and(b5,Bool.and(b6,Bool.and(b7,Bool.and(b8,Bool.and(b9,b10))))))),
          check_rooted_complete(n,size,m,c,ro),j3)
      Lookup.and_join(b1,Bool.and(b2,Bool.and(b3,Bool.and(b4,Bool.and(b5,Bool.and(b6,Bool.and(b7,Bool.and(b8,Bool.and(b9,b10)))))))),
        check_typed_complete(n,size,m,c,ty),j2)
    ))

# [proof->req~clafer-finite-checker~1]
def malformed_rejected(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    ntyped: Structural.Typed(n,Index.At(size),m,Candidate.realize(n,size,c)) -> Empty) ->
    {Checker.check_occ(n,size,m,c) == False{} : Bool}:
  bool_eq_false_of_not_true(Checker.check_occ(n,size,m,c),Checker.check_occ(n,size,m,c),{==},
    hok =>
      ntyped(check_typed_sound(n,size,m,c,
        Lookup.and_left(Checker.check_typed(n,size,m,c),
          Bool.and(Checker.check_rooted(n,size,m,c),
          Bool.and(Checker.check_inherits(n,size,m,c),
          Bool.and(Checker.check_abstracts(n,size,m,c),
          Bool.and(Checker.check_parents(n,size,m,c),
          Bool.and(Checker.check_references(n,size,m,c),
          Bool.and(Checker.check_keys(n,size,m,c),
          Bool.and(Checker.check_multiplicities(n,size,m,c),
          Bool.and(Checker.check_groups(n,size,m,c),
                   Checker.check_declaration_disjoint(n,size,m,c))))))))),hok))))

# ============================================================================
# Section 4: Diagnostic failed_predicates Agreement
# ============================================================================

def ListConsOnly(xs: List<&2,Checker.PredicateTag>) -> Type:
  match xs:
    case []: Empty
    case x <> rest: Unit

def cons_not_nil(-x: Checker.PredicateTag, -rest: List<&2,Checker.PredicateTag>,
    eq: {x <> rest == [] : List<&2,Checker.PredicateTag>}) -> Empty:
  %eq : ListConsOnly(_)
  Unit{}

def prepend_nil_left(+b: Bool, +tag: Checker.PredicateTag, -rest: List<&2,Checker.PredicateTag>,
    h: {Checker.prepend_if_false(b,tag,rest) == [] : List<&2,Checker.PredicateTag>}) ->
    {b == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: Index.absurd({False{} == True{} : Bool},cons_not_nil(tag,rest,h))

def prepend_nil_right(+b: Bool, +tag: Checker.PredicateTag, -rest: List<&2,Checker.PredicateTag>,
    h: {Checker.prepend_if_false(b,tag,rest) == [] : List<&2,Checker.PredicateTag>}) ->
    {rest == [] : List<&2,Checker.PredicateTag>}:
  match b:
    case True{}: h
    case False{}: Index.absurd({rest == [] : List<&2,Checker.PredicateTag>},cons_not_nil(tag,rest,h))

def prepend_nil_join(-b: Bool, +tag: Checker.PredicateTag, -rest: List<&2,Checker.PredicateTag>,
    hb: {b == True{} : Bool}, hrest: {rest == [] : List<&2,Checker.PredicateTag>}) ->
    {Checker.prepend_if_false(b,tag,rest) == [] : List<&2,Checker.PredicateTag>}:
  %Equal.sym(Bool,b,True{},hb) :
    {Checker.prepend_if_false(_,tag,rest) == [] : List<&2,Checker.PredicateTag>}
  hrest

# [proof->req~clafer-finite-checker~1]
def failed_predicates_nil_to(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +hnil: {Checker.failed_predicates(n,size,m,c) == [] : List<&2,Checker.PredicateTag>}) ->
    {Checker.check_occ(n,size,m,c) == True{} : Bool}:
  +b1: Bool = Checker.check_typed(n,size,m,c)
  +b2: Bool = Checker.check_rooted(n,size,m,c)
  +b3: Bool = Checker.check_inherits(n,size,m,c)
  +b10: Bool = Checker.check_declaration_disjoint(n,size,m,c)
  +b4: Bool = Checker.check_abstracts(n,size,m,c)
  +b5: Bool = Checker.check_parents(n,size,m,c)
  +b6: Bool = Checker.check_references(n,size,m,c)
  +b7: Bool = Checker.check_keys(n,size,m,c)
  +b8: Bool = Checker.check_multiplicities(n,size,m,c)
  +b9: Bool = Checker.check_groups(n,size,m,c)
  +l9: List<&2,Checker.PredicateTag> = Checker.prepend_if_false(b9,Checker.Groups{},[])
  +l8: List<&2,Checker.PredicateTag> = Checker.prepend_if_false(b8,Checker.Multiplicities{},l9)
  +l7: List<&2,Checker.PredicateTag> = Checker.prepend_if_false(b7,Checker.Keys{},l8)
  +l6: List<&2,Checker.PredicateTag> = Checker.prepend_if_false(b6,Checker.References{},l7)
  +l5: List<&2,Checker.PredicateTag> = Checker.prepend_if_false(b5,Checker.Parents{},l6)
  +l4: List<&2,Checker.PredicateTag> = Checker.prepend_if_false(b4,Checker.Abstracts{},l5)
  +l10: List<&2,Checker.PredicateTag> = Checker.prepend_if_false(b10,Checker.DeclarationDisjoint{},l4)
  +l3: List<&2,Checker.PredicateTag> = Checker.prepend_if_false(b3,Checker.Inherits{},l10)
  +l2: List<&2,Checker.PredicateTag> = Checker.prepend_if_false(b2,Checker.Rooted{},l3)
  +h1: {b1 == True{} : Bool} = prepend_nil_left(b1,Checker.Typed{},l2,hnil)
  +t2: {l2 == [] : List<&2,Checker.PredicateTag>} = prepend_nil_right(b1,Checker.Typed{},l2,hnil)
  +h2: {b2 == True{} : Bool} = prepend_nil_left(b2,Checker.Rooted{},l3,t2)
  +t3: {l3 == [] : List<&2,Checker.PredicateTag>} = prepend_nil_right(b2,Checker.Rooted{},l3,t2)
  +h3: {b3 == True{} : Bool} = prepend_nil_left(b3,Checker.Inherits{},l10,t3)
  +t10: {l10 == [] : List<&2,Checker.PredicateTag>} = prepend_nil_right(b3,Checker.Inherits{},l10,t3)
  +h10: {b10 == True{} : Bool} = prepend_nil_left(b10,Checker.DeclarationDisjoint{},l4,t10)
  +t4: {l4 == [] : List<&2,Checker.PredicateTag>} = prepend_nil_right(b10,Checker.DeclarationDisjoint{},l4,t10)
  +h4: {b4 == True{} : Bool} = prepend_nil_left(b4,Checker.Abstracts{},l5,t4)
  +t5: {l5 == [] : List<&2,Checker.PredicateTag>} = prepend_nil_right(b4,Checker.Abstracts{},l5,t4)
  +h5: {b5 == True{} : Bool} = prepend_nil_left(b5,Checker.Parents{},l6,t5)
  +t6: {l6 == [] : List<&2,Checker.PredicateTag>} = prepend_nil_right(b5,Checker.Parents{},l6,t5)
  +h6: {b6 == True{} : Bool} = prepend_nil_left(b6,Checker.References{},l7,t6)
  +t7: {l7 == [] : List<&2,Checker.PredicateTag>} = prepend_nil_right(b6,Checker.References{},l7,t6)
  +h7: {b7 == True{} : Bool} = prepend_nil_left(b7,Checker.Keys{},l8,t7)
  +t8: {l8 == [] : List<&2,Checker.PredicateTag>} = prepend_nil_right(b7,Checker.Keys{},l8,t7)
  +h8: {b8 == True{} : Bool} = prepend_nil_left(b8,Checker.Multiplicities{},l9,t8)
  +t9: {l9 == [] : List<&2,Checker.PredicateTag>} = prepend_nil_right(b8,Checker.Multiplicities{},l9,t8)
  +h9: {b9 == True{} : Bool} = prepend_nil_left(b9,Checker.Groups{},[],t9)
  +j9: {Bool.and(b9,b10) == True{} : Bool} = Lookup.and_join(b9,b10,h9,h10)
  +j8: {Bool.and(b8,Bool.and(b9,b10)) == True{} : Bool} = Lookup.and_join(b8,Bool.and(b9,b10),h8,j9)
  +j7: {Bool.and(b7,Bool.and(b8,Bool.and(b9,b10))) == True{} : Bool} =
    Lookup.and_join(b7,Bool.and(b8,Bool.and(b9,b10)),h7,j8)
  +j6: {Bool.and(b6,Bool.and(b7,Bool.and(b8,Bool.and(b9,b10)))) == True{} : Bool} =
    Lookup.and_join(b6,Bool.and(b7,Bool.and(b8,Bool.and(b9,b10))),h6,j7)
  +j5: {Bool.and(b5,Bool.and(b6,Bool.and(b7,Bool.and(b8,Bool.and(b9,b10))))) == True{} : Bool} =
    Lookup.and_join(b5,Bool.and(b6,Bool.and(b7,Bool.and(b8,Bool.and(b9,b10)))),h5,j6)
  +j4: {Bool.and(b4,Bool.and(b5,Bool.and(b6,Bool.and(b7,Bool.and(b8,Bool.and(b9,b10)))))) == True{} : Bool} =
    Lookup.and_join(b4,Bool.and(b5,Bool.and(b6,Bool.and(b7,Bool.and(b8,Bool.and(b9,b10))))),h4,j5)
  +j3: {Bool.and(b3,Bool.and(b4,Bool.and(b5,Bool.and(b6,Bool.and(b7,Bool.and(b8,Bool.and(b9,b10))))))) == True{} : Bool} =
    Lookup.and_join(b3,Bool.and(b4,Bool.and(b5,Bool.and(b6,Bool.and(b7,Bool.and(b8,Bool.and(b9,b10)))))),h3,j4)
  +j2: {Bool.and(b2,Bool.and(b3,Bool.and(b4,Bool.and(b5,Bool.and(b6,Bool.and(b7,Bool.and(b8,Bool.and(b9,b10)))))))) == True{} : Bool} =
    Lookup.and_join(b2,Bool.and(b3,Bool.and(b4,Bool.and(b5,Bool.and(b6,Bool.and(b7,Bool.and(b8,Bool.and(b9,b10))))))),h2,j3)
  Lookup.and_join(b1,Bool.and(b2,Bool.and(b3,Bool.and(b4,Bool.and(b5,Bool.and(b6,Bool.and(b7,Bool.and(b8,Bool.and(b9,b10)))))))),h1,j2)

# [proof->req~clafer-finite-checker~1]
def failed_predicates_nil_of(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +hok: {Checker.check_occ(n,size,m,c) == True{} : Bool}) ->
    {Checker.failed_predicates(n,size,m,c) == [] : List<&2,Checker.PredicateTag>}:
  +b1: Bool = Checker.check_typed(n,size,m,c)
  +b2: Bool = Checker.check_rooted(n,size,m,c)
  +b3: Bool = Checker.check_inherits(n,size,m,c)
  +b4: Bool = Checker.check_abstracts(n,size,m,c)
  +b5: Bool = Checker.check_parents(n,size,m,c)
  +b6: Bool = Checker.check_references(n,size,m,c)
  +b7: Bool = Checker.check_keys(n,size,m,c)
  +b8: Bool = Checker.check_multiplicities(n,size,m,c)
  +b9: Bool = Checker.check_groups(n,size,m,c)
  +b10: Bool = Checker.check_declaration_disjoint(n,size,m,c)
  +r9: Bool = Bool.and(b9,b10)
  +r8: Bool = Bool.and(b8,r9)
  +r7: Bool = Bool.and(b7,r8)
  +r6: Bool = Bool.and(b6,r7)
  +r5: Bool = Bool.and(b5,r6)
  +r4: Bool = Bool.and(b4,r5)
  +r3: Bool = Bool.and(b3,r4)
  +r2: Bool = Bool.and(b2,r3)
  +h1: {b1 == True{} : Bool} = Lookup.and_left(b1,r2,hok)
  +t2: {r2 == True{} : Bool} = Lookup.and_right(b1,r2,hok)
  +h2: {b2 == True{} : Bool} = Lookup.and_left(b2,r3,t2)
  +t3: {r3 == True{} : Bool} = Lookup.and_right(b2,r3,t2)
  +h3: {b3 == True{} : Bool} = Lookup.and_left(b3,r4,t3)
  +t4: {r4 == True{} : Bool} = Lookup.and_right(b3,r4,t3)
  +h4: {b4 == True{} : Bool} = Lookup.and_left(b4,r5,t4)
  +t5: {r5 == True{} : Bool} = Lookup.and_right(b4,r5,t4)
  +h5: {b5 == True{} : Bool} = Lookup.and_left(b5,r6,t5)
  +t6: {r6 == True{} : Bool} = Lookup.and_right(b5,r6,t5)
  +h6: {b6 == True{} : Bool} = Lookup.and_left(b6,r7,t6)
  +t7: {r7 == True{} : Bool} = Lookup.and_right(b6,r7,t6)
  +h7: {b7 == True{} : Bool} = Lookup.and_left(b7,r8,t7)
  +t8: {r8 == True{} : Bool} = Lookup.and_right(b7,r8,t7)
  +h8: {b8 == True{} : Bool} = Lookup.and_left(b8,r9,t8)
  +t9: {r9 == True{} : Bool} = Lookup.and_right(b8,r9,t8)
  +h9: {b9 == True{} : Bool} = Lookup.and_left(b9,b10,t9)
  +h10: {b10 == True{} : Bool} = Lookup.and_right(b9,b10,t9)
  +p9: {Checker.prepend_if_false(b9,Checker.Groups{},[]) == [] : List<&2,Checker.PredicateTag>} =
    prepend_nil_join(b9,Checker.Groups{},[],h9,{==})
  +p8: {Checker.prepend_if_false(b8,Checker.Multiplicities{},
      Checker.prepend_if_false(b9,Checker.Groups{},[])) == [] : List<&2,Checker.PredicateTag>} =
    prepend_nil_join(b8,Checker.Multiplicities{},Checker.prepend_if_false(b9,Checker.Groups{},[]),h8,p9)
  +p7: {Checker.prepend_if_false(b7,Checker.Keys{},
      Checker.prepend_if_false(b8,Checker.Multiplicities{},
      Checker.prepend_if_false(b9,Checker.Groups{},[]))) == [] : List<&2,Checker.PredicateTag>} =
    prepend_nil_join(b7,Checker.Keys{},
      Checker.prepend_if_false(b8,Checker.Multiplicities{},
      Checker.prepend_if_false(b9,Checker.Groups{},[])),h7,p8)
  +p6: {Checker.prepend_if_false(b6,Checker.References{},
      Checker.prepend_if_false(b7,Checker.Keys{},
      Checker.prepend_if_false(b8,Checker.Multiplicities{},
      Checker.prepend_if_false(b9,Checker.Groups{},[])))) == [] : List<&2,Checker.PredicateTag>} =
    prepend_nil_join(b6,Checker.References{},
      Checker.prepend_if_false(b7,Checker.Keys{},
      Checker.prepend_if_false(b8,Checker.Multiplicities{},
      Checker.prepend_if_false(b9,Checker.Groups{},[]))),h6,p7)
  +p5: {Checker.prepend_if_false(b5,Checker.Parents{},
      Checker.prepend_if_false(b6,Checker.References{},
      Checker.prepend_if_false(b7,Checker.Keys{},
      Checker.prepend_if_false(b8,Checker.Multiplicities{},
      Checker.prepend_if_false(b9,Checker.Groups{},[]))))) == [] : List<&2,Checker.PredicateTag>} =
    prepend_nil_join(b5,Checker.Parents{},
      Checker.prepend_if_false(b6,Checker.References{},
      Checker.prepend_if_false(b7,Checker.Keys{},
      Checker.prepend_if_false(b8,Checker.Multiplicities{},
      Checker.prepend_if_false(b9,Checker.Groups{},[])))),h5,p6)
  +p4: {Checker.prepend_if_false(b4,Checker.Abstracts{},
      Checker.prepend_if_false(b5,Checker.Parents{},
      Checker.prepend_if_false(b6,Checker.References{},
      Checker.prepend_if_false(b7,Checker.Keys{},
      Checker.prepend_if_false(b8,Checker.Multiplicities{},
      Checker.prepend_if_false(b9,Checker.Groups{},[])))))) == [] : List<&2,Checker.PredicateTag>} =
    prepend_nil_join(b4,Checker.Abstracts{},
      Checker.prepend_if_false(b5,Checker.Parents{},
      Checker.prepend_if_false(b6,Checker.References{},
      Checker.prepend_if_false(b7,Checker.Keys{},
      Checker.prepend_if_false(b8,Checker.Multiplicities{},
      Checker.prepend_if_false(b9,Checker.Groups{},[]))))),h4,p5)
  +p10: {Checker.prepend_if_false(b10,Checker.DeclarationDisjoint{},
      Checker.prepend_if_false(b4,Checker.Abstracts{},
      Checker.prepend_if_false(b5,Checker.Parents{},
      Checker.prepend_if_false(b6,Checker.References{},
      Checker.prepend_if_false(b7,Checker.Keys{},
      Checker.prepend_if_false(b8,Checker.Multiplicities{},
      Checker.prepend_if_false(b9,Checker.Groups{},[]))))))) == [] : List<&2,Checker.PredicateTag>} =
    prepend_nil_join(b10,Checker.DeclarationDisjoint{},
      Checker.prepend_if_false(b4,Checker.Abstracts{},
      Checker.prepend_if_false(b5,Checker.Parents{},
      Checker.prepend_if_false(b6,Checker.References{},
      Checker.prepend_if_false(b7,Checker.Keys{},
      Checker.prepend_if_false(b8,Checker.Multiplicities{},
      Checker.prepend_if_false(b9,Checker.Groups{},[])))))),h10,p4)
  +p3: {Checker.prepend_if_false(b3,Checker.Inherits{},
      Checker.prepend_if_false(b10,Checker.DeclarationDisjoint{},
      Checker.prepend_if_false(b4,Checker.Abstracts{},
      Checker.prepend_if_false(b5,Checker.Parents{},
      Checker.prepend_if_false(b6,Checker.References{},
      Checker.prepend_if_false(b7,Checker.Keys{},
      Checker.prepend_if_false(b8,Checker.Multiplicities{},
      Checker.prepend_if_false(b9,Checker.Groups{},[])))))))) == [] : List<&2,Checker.PredicateTag>} =
    prepend_nil_join(b3,Checker.Inherits{},
      Checker.prepend_if_false(b10,Checker.DeclarationDisjoint{},
      Checker.prepend_if_false(b4,Checker.Abstracts{},
      Checker.prepend_if_false(b5,Checker.Parents{},
      Checker.prepend_if_false(b6,Checker.References{},
      Checker.prepend_if_false(b7,Checker.Keys{},
      Checker.prepend_if_false(b8,Checker.Multiplicities{},
      Checker.prepend_if_false(b9,Checker.Groups{},[]))))))),h3,p10)
  +p2: {Checker.prepend_if_false(b2,Checker.Rooted{},
      Checker.prepend_if_false(b3,Checker.Inherits{},
      Checker.prepend_if_false(b10,Checker.DeclarationDisjoint{},
      Checker.prepend_if_false(b4,Checker.Abstracts{},
      Checker.prepend_if_false(b5,Checker.Parents{},
      Checker.prepend_if_false(b6,Checker.References{},
      Checker.prepend_if_false(b7,Checker.Keys{},
      Checker.prepend_if_false(b8,Checker.Multiplicities{},
      Checker.prepend_if_false(b9,Checker.Groups{},[]))))))))) == [] : List<&2,Checker.PredicateTag>} =
    prepend_nil_join(b2,Checker.Rooted{},
      Checker.prepend_if_false(b3,Checker.Inherits{},
      Checker.prepend_if_false(b10,Checker.DeclarationDisjoint{},
      Checker.prepend_if_false(b4,Checker.Abstracts{},
      Checker.prepend_if_false(b5,Checker.Parents{},
      Checker.prepend_if_false(b6,Checker.References{},
      Checker.prepend_if_false(b7,Checker.Keys{},
      Checker.prepend_if_false(b8,Checker.Multiplicities{},
      Checker.prepend_if_false(b9,Checker.Groups{},[])))))))),h2,p3)
  prepend_nil_join(b1,Checker.Typed{},
    Checker.prepend_if_false(b2,Checker.Rooted{},
    Checker.prepend_if_false(b3,Checker.Inherits{},
    Checker.prepend_if_false(b10,Checker.DeclarationDisjoint{},
    Checker.prepend_if_false(b4,Checker.Abstracts{},
    Checker.prepend_if_false(b5,Checker.Parents{},
    Checker.prepend_if_false(b6,Checker.References{},
    Checker.prepend_if_false(b7,Checker.Keys{},
    Checker.prepend_if_false(b8,Checker.Multiplicities{},
    Checker.prepend_if_false(b9,Checker.Groups{},[]))))))))),h1,p2)

# ============================================================================
# Section 5: Supported Inherited-Realization Compatibility
# ============================================================================

# [proof->req~clafer-inherited-realization~1]
def supported_checker_compatibility_to(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +size: Nat, +c: Candidate.Candidate<Core.entry_count(ast),size>,
    selected: InhCore.Selected(Core.entry_count(ast),InhCore.of_ast(ast,rf)),
    +sup: Core.Supported<Core.entry_count(ast),Core.erase_code(ast,rf)>,
    +hok: {Checker.check_occ(Core.entry_count(ast),size,Core.erase_code(ast,rf),c) == True{} : Bool}) ->
    InhCore.Satisfies<Core.entry_count(ast),Index.At(size),InhCore.of_ast(ast,rf),
      Candidate.realize(Core.entry_count(ast),size,c)>:
  InhCompat.supported_input_compatibility_of(ast,rf,Index.At(size),
    Candidate.realize(Core.entry_count(ast),size,c),selected,sup,
    checks_sound(Core.entry_count(ast),size,Core.erase_code(ast,rf),c,hok))

# [proof->req~clafer-inherited-realization~1]
def supported_checker_compatibility_of(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +size: Nat, +c: Candidate.Candidate<Core.entry_count(ast),size>,
    selected: InhCore.Selected(Core.entry_count(ast),InhCore.of_ast(ast,rf)),
    +sup: Core.Supported<Core.entry_count(ast),Core.erase_code(ast,rf)>,
    sat: InhCore.Satisfies<Core.entry_count(ast),Index.At(size),InhCore.of_ast(ast,rf),
      Candidate.realize(Core.entry_count(ast),size,c)>) ->
    {Checker.check_occ(Core.entry_count(ast),size,Core.erase_code(ast,rf),c) == True{} : Bool}:
  checks_complete(Core.entry_count(ast),size,Core.erase_code(ast,rf),c,
    InhCompat.supported_input_compatibility_to(ast,rf,Index.At(size),
      Candidate.realize(Core.entry_count(ast),size,c),selected,sup,sat))
