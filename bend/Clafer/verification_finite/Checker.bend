import Base
import ./Candidate.bend as Candidate
import ./Count.bend as Count
import ../structural_semantics/Core.bend as Core
import ../compile_structure/DecideWF.bend as DecideWF
import ../mcs_family/Reference.bend as FamilyRef
import ../../DPGraph/multiplicity/Finite.bend as Finite
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Builtin

# SoSyM §6.1–6.2; Clafer.Verification.Finite (check), Examples (collapseMutant,
# upperBoundMutant), and ImportMain (failedPredicates):
# Pure executable finite structural checker with zero proofs so single-site
# mutation of `check` keeps this module well-typed and kernel-verified.

# ============================================================================
# Section 1: Stratified Finite Quantifier Queries (Levels 0–3)
# ============================================================================

def opt_head_bit(+n: Nat, +size: Nat, +c: Candidate.Candidate<n,size>,
    o: Maybe<&2,Index.At(n)>, +x: Index.At(size)) -> Bool:
  match o:
    case None{}: False{}
    case Some{d}: Candidate.head_bit(n,size,c,d,x)

type Q0Decl<+n: Nat, +size: Nat> is Data:
  Q0RootNotOther{}
  Q0NonRootHead{+x: Index.At(size)}
  Q0AbstractSub{+d: Index.At(n), +x: Index.At(size)}

def eval_q0_decl(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +q: Q0Decl<n,size>, +i: Index.At(n)) -> Bool:
  match q:
    case Q0RootNotOther{}:
      DecideWF.imp_bool(
        Bool.not(Core.idx_eq(n,i,Core.core_root(n,m))),
        Bool.not(Candidate.head_bit(n,size,c,i,Candidate.cand_root(n,size,c))))
    case Q0NonRootHead{x}:
      Bool.and(
        Bool.not(Core.idx_eq(n,i,Core.core_root(n,m))),
        Candidate.head_bit(n,size,c,i,x))
    case Q0AbstractSub{d,x}:
      Bool.and(
        Core.opt_idx_eq(n,Core.row_super(n,m,i),Some{d}),
        Candidate.head_bit(n,size,c,i,x))

def vec_q0_decl(+k: Nat, +n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +q: Q0Decl<n,size>, +ds: Finite.Vec(Index.At(n),k)) -> Finite.Vec(Bool,k):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match ds:
        case Finite.Cell{i,it}:
          Finite.Cell{eval_q0_decl(n,size,m,c,q,i),vec_q0_decl(p,n,size,m,c,q,it)}

def all_q0_decl(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +q: Q0Decl<n,size>) -> Bool:
  Core.vec_all_true(n,vec_q0_decl(n,n,size,m,c,q,Core.indices_vec(n)))

def any_q0_decl(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +q: Q0Decl<n,size>) -> Bool:
  Core.vec_any_true(n,vec_q0_decl(n,n,size,m,c,q,Core.indices_vec(n)))

type Q0Obj<+n: Nat, +size: Nat> is Data:
  Q0ContainsTypedX{+d: Index.At(n), +p: Index.At(size)}
  Q0DerefTypedT{+d: Index.At(n), +x: Index.At(size)}
  Q0RootOnly{}
  Q0Inherits{+d: Index.At(n), +sup: Index.At(n)}
  Q0DisjPair{+e1: Index.At(n), +e2: Index.At(n)}
  Q0HasParent{+d: Index.At(n), +x: Index.At(size)}
  Q0UniqueParent2{+d: Index.At(n), +x: Index.At(size), +p1: Index.At(size)}
  Q0HasDeref{+d: Index.At(n), +x: Index.At(size)}
  Q0UniqueDeref2{+d: Index.At(n), +x: Index.At(size), +t1: Index.At(size)}
  Q0SameParent{+d: Index.At(n), +x: Index.At(size), +y: Index.At(size)}
  Q0SameDeref{+d: Index.At(n), +x: Index.At(size), +y: Index.At(size)}
  Q0Mult{+d: Index.At(n), +par_d: Index.At(n)}
  Q0Group{+d: Index.At(n)}

def eval_q0_obj(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +q: Q0Obj<n,size>, +j: Index.At(size)) -> Bool:
  match q:
    case Q0ContainsTypedX{d,p}:
      DecideWF.imp_bool(
        Candidate.contains_bit(n,size,c,d,p,j),
        Bool.and(
          Candidate.head_bit(n,size,c,d,j),
          opt_head_bit(n,size,c,Core.row_parent(n,m,d),p)))
    case Q0DerefTypedT{d,x}:
      DecideWF.imp_bool(
        Candidate.deref_bit(n,size,c,d,x,j),
        Bool.and(
          Candidate.head_bit(n,size,c,d,x),
          opt_head_bit(n,size,c,Core.row_target(n,m,d),j)))
    case Q0RootOnly{}:
      DecideWF.imp_bool(
        Candidate.head_bit(n,size,c,Core.core_root(n,m),j),
        Core.idx_eq(size,j,Candidate.cand_root(n,size,c)))
    case Q0Inherits{d,sup}:
      DecideWF.imp_bool(
        Candidate.head_bit(n,size,c,d,j),
        Candidate.head_bit(n,size,c,sup,j))
    case Q0DisjPair{e1,e2}:
      Bool.not(Bool.and(Candidate.head_bit(n,size,c,e1,j),Candidate.head_bit(n,size,c,e2,j)))
    case Q0HasParent{d,x}:
      Candidate.contains_bit(n,size,c,d,j,x)
    case Q0UniqueParent2{d,x,p1}:
      DecideWF.imp_bool(
        Candidate.contains_bit(n,size,c,d,j,x),
        Core.idx_eq(size,p1,j))
    case Q0HasDeref{d,x}:
      Candidate.deref_bit(n,size,c,d,x,j)
    case Q0UniqueDeref2{d,x,t1}:
      DecideWF.imp_bool(
        Candidate.deref_bit(n,size,c,d,x,j),
        Core.idx_eq(size,t1,j))
    case Q0SameParent{d,x,y}:
      Bool.and(Candidate.contains_bit(n,size,c,d,j,x),Candidate.contains_bit(n,size,c,d,j,y))
    case Q0SameDeref{d,x,y}:
      Bool.and(Candidate.deref_bit(n,size,c,d,x,j),Candidate.deref_bit(n,size,c,d,y,j))
    case Q0Mult{d,par_d}:
      DecideWF.imp_bool(
        Candidate.head_bit(n,size,c,par_d,j),
        Count.count_in_range_bool(Core.row_mult(n,m,d),Count.contains_count(n,size,c,d,j)))
    case Q0Group{d}:
      DecideWF.imp_bool(
        Candidate.head_bit(n,size,c,d,j),
        Count.count_in_range_bool(Core.group_at(n,m,d),Count.child_count(n,size,m,c,d,j)))

def vec_q0_obj(+k: Nat, +n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +q: Q0Obj<n,size>, +js: Finite.Vec(Index.At(size),k)) -> Finite.Vec(Bool,k):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match js:
        case Finite.Cell{j,jt}:
          Finite.Cell{eval_q0_obj(n,size,m,c,q,j),vec_q0_obj(p,n,size,m,c,q,jt)}

def all_q0_obj(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +q: Q0Obj<n,size>) -> Bool:
  Core.vec_all_true(size,vec_q0_obj(size,n,size,m,c,q,Core.indices_vec(size)))

def any_q0_obj(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +q: Q0Obj<n,size>) -> Bool:
  Core.vec_any_true(size,vec_q0_obj(size,n,size,m,c,q,Core.indices_vec(size)))

type Q1Decl<+n: Nat, +size: Nat> is Data:
  Q1AbstractDisjE2{+d: Index.At(n), +e1: Index.At(n)}
  Q1DeclDisjE{+d: Index.At(n)}

def eval_q1_decl(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +q: Q1Decl<n,size>, +i: Index.At(n)) -> Bool:
  match q:
    case Q1AbstractDisjE2{d,e1}:
      DecideWF.imp_bool(
        Bool.and(Core.opt_idx_eq(n,Core.row_super(n,m,i),Some{d}),Bool.not(Core.idx_eq(n,e1,i))),
        all_q0_obj(n,size,m,c,Q0DisjPair{e1,i}))
    case Q1DeclDisjE{d}:
      Bool.or(
        Bool.or(Core.decide_ancestor(n,m,d,i),Core.decide_ancestor(n,m,i,d)),
        all_q0_obj(n,size,m,c,Q0DisjPair{d,i}))

def vec_q1_decl(+k: Nat, +n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +q: Q1Decl<n,size>, +ds: Finite.Vec(Index.At(n),k)) -> Finite.Vec(Bool,k):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match ds:
        case Finite.Cell{i,it}:
          Finite.Cell{eval_q1_decl(n,size,m,c,q,i),vec_q1_decl(p,n,size,m,c,q,it)}

def all_q1_decl(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +q: Q1Decl<n,size>) -> Bool:
  Core.vec_all_true(n,vec_q1_decl(n,n,size,m,c,q,Core.indices_vec(n)))

type Q1Obj<+n: Nat, +size: Nat> is Data:
  Q1ContainsTypedP{+d: Index.At(n)}
  Q1DerefTypedX{+d: Index.At(n)}
  Q1RootCover{}
  Q1AbstractCover{+d: Index.At(n)}
  Q1UniqueParent1{+d: Index.At(n), +x: Index.At(size)}
  Q1UniqueDeref1{+d: Index.At(n), +x: Index.At(size)}
  Q1KeyY{+d: Index.At(n), +x: Index.At(size)}

def eval_q1_obj(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +q: Q1Obj<n,size>, +j: Index.At(size)) -> Bool:
  match q:
    case Q1ContainsTypedP{d}:
      all_q0_obj(n,size,m,c,Q0ContainsTypedX{d,j})
    case Q1DerefTypedX{d}:
      all_q0_obj(n,size,m,c,Q0DerefTypedT{d,j})
    case Q1RootCover{}:
      Bool.or(
        Core.idx_eq(size,j,Candidate.cand_root(n,size,c)),
        any_q0_decl(n,size,m,c,Q0NonRootHead{j}))
    case Q1AbstractCover{d}:
      DecideWF.imp_bool(
        Candidate.head_bit(n,size,c,d,j),
        any_q0_decl(n,size,m,c,Q0AbstractSub{d,j}))
    case Q1UniqueParent1{d,x}:
      DecideWF.imp_bool(
        Candidate.contains_bit(n,size,c,d,j,x),
        all_q0_obj(n,size,m,c,Q0UniqueParent2{d,x,j}))
    case Q1UniqueDeref1{d,x}:
      DecideWF.imp_bool(
        Candidate.deref_bit(n,size,c,d,x,j),
        all_q0_obj(n,size,m,c,Q0UniqueDeref2{d,x,j}))
    case Q1KeyY{d,x}:
      DecideWF.imp_bool(
        Bool.and(
          Candidate.head_bit(n,size,c,d,j),
          Bool.and(
            any_q0_obj(n,size,m,c,Q0SameParent{d,x,j}),
            any_q0_obj(n,size,m,c,Q0SameDeref{d,x,j}))),
        Core.idx_eq(size,x,j))

def vec_q1_obj(+k: Nat, +n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +q: Q1Obj<n,size>, +js: Finite.Vec(Index.At(size),k)) -> Finite.Vec(Bool,k):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match js:
        case Finite.Cell{j,jt}:
          Finite.Cell{eval_q1_obj(n,size,m,c,q,j),vec_q1_obj(p,n,size,m,c,q,jt)}

def all_q1_obj(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +q: Q1Obj<n,size>) -> Bool:
  Core.vec_all_true(size,vec_q1_obj(size,n,size,m,c,q,Core.indices_vec(size)))

type Q2Decl<+n: Nat, +size: Nat> is Data:
  Q2AbstractDisjE1{+d: Index.At(n)}

def eval_q2_decl(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +q: Q2Decl<n,size>, +i: Index.At(n)) -> Bool:
  match q:
    case Q2AbstractDisjE1{d}:
      DecideWF.imp_bool(
        Core.opt_idx_eq(n,Core.row_super(n,m,i),Some{d}),
        all_q1_decl(n,size,m,c,Q1AbstractDisjE2{d,i}))

def vec_q2_decl(+k: Nat, +n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +q: Q2Decl<n,size>, +ds: Finite.Vec(Index.At(n),k)) -> Finite.Vec(Bool,k):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match ds:
        case Finite.Cell{i,it}:
          Finite.Cell{eval_q2_decl(n,size,m,c,q,i),vec_q2_decl(p,n,size,m,c,q,it)}

def all_q2_decl(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +q: Q2Decl<n,size>) -> Bool:
  Core.vec_all_true(n,vec_q2_decl(n,n,size,m,c,q,Core.indices_vec(n)))

type Q2Obj<+n: Nat, +size: Nat> is Data:
  Q2ParentsX{+d: Index.At(n)}
  Q2ReferencesX{+d: Index.At(n)}
  Q2KeyX{+d: Index.At(n)}

def eval_q2_obj(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +q: Q2Obj<n,size>, +j: Index.At(size)) -> Bool:
  match q:
    case Q2ParentsX{d}:
      DecideWF.imp_bool(
        Candidate.head_bit(n,size,c,d,j),
        Bool.and(
          any_q0_obj(n,size,m,c,Q0HasParent{d,j}),
          all_q1_obj(n,size,m,c,Q1UniqueParent1{d,j})))
    case Q2ReferencesX{d}:
      DecideWF.imp_bool(
        Candidate.head_bit(n,size,c,d,j),
        Bool.and(
          any_q0_obj(n,size,m,c,Q0HasDeref{d,j}),
          all_q1_obj(n,size,m,c,Q1UniqueDeref1{d,j})))
    case Q2KeyX{d}:
      DecideWF.imp_bool(
        Candidate.head_bit(n,size,c,d,j),
        all_q1_obj(n,size,m,c,Q1KeyY{d,j}))

def vec_q2_obj(+k: Nat, +n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +q: Q2Obj<n,size>, +js: Finite.Vec(Index.At(size),k)) -> Finite.Vec(Bool,k):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match js:
        case Finite.Cell{j,jt}:
          Finite.Cell{eval_q2_obj(n,size,m,c,q,j),vec_q2_obj(p,n,size,m,c,q,jt)}

def all_q2_obj(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +q: Q2Obj<n,size>) -> Bool:
  Core.vec_all_true(size,vec_q2_obj(size,n,size,m,c,q,Core.indices_vec(size)))

type Q3Decl is Data:
  Q3ContainsTyped{}
  Q3DerefTyped{}
  Q3Inherits{}
  Q3Abstracts{}
  Q3Parents{}
  Q3References{}
  Q3Keys{}
  Q3Multiplicities{}
  Q3Groups{}
  Q3DeclDisjoint{}

def inherits_opt(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), sup_opt: Maybe<&2,Index.At(n)>) -> Bool:
  match sup_opt:
    case None{}: True{}
    case Some{sup}: all_q0_obj(n,size,m,c,Q0Inherits{d,sup})

def abstracts_flag(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), is_abs: Bool) -> Bool:
  match is_abs:
    case False{}: True{}
    case True{}:
      Bool.and(
        all_q1_obj(n,size,m,c,Q1AbstractCover{d}),
        all_q2_decl(n,size,m,c,Q2AbstractDisjE1{d}))

def parents_opt(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), par_opt: Maybe<&2,Index.At(n)>) -> Bool:
  match par_opt:
    case None{}: True{}
    case Some{par_d}: all_q2_obj(n,size,m,c,Q2ParentsX{d})

def references_opt(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), tgt_opt: Maybe<&2,Index.At(n)>) -> Bool:
  match tgt_opt:
    case None{}: True{}
    case Some{tgt_d}: all_q2_obj(n,size,m,c,Q2ReferencesX{d})

def keys_ref(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), r: FamilyRef.Reference<Index.At(n)>) -> Bool:
  match r:
    case FamilyRef.Basic{}: True{}
    case FamilyRef.Bag{tgt}: True{}
    case FamilyRef.Set{tgt}: all_q2_obj(n,size,m,c,Q2KeyX{d})

def mult_opt(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), par_opt: Maybe<&2,Index.At(n)>) -> Bool:
  match par_opt:
    case None{}: True{}
    case Some{par_d}: all_q0_obj(n,size,m,c,Q0Mult{d,par_d})

def groups_flag(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), is_abs: Bool) -> Bool:
  match is_abs:
    case True{}: True{}
    case False{}: all_q0_obj(n,size,m,c,Q0Group{d})

def eval_q3_decl(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +q: Q3Decl, +d: Index.At(n)) -> Bool:
  match q:
    case Q3ContainsTyped{}:
      all_q1_obj(n,size,m,c,Q1ContainsTypedP{d})
    case Q3DerefTyped{}:
      all_q1_obj(n,size,m,c,Q1DerefTypedX{d})
    case Q3Inherits{}:
      inherits_opt(n,size,m,c,d,Core.row_super(n,m,d))
    case Q3Abstracts{}:
      abstracts_flag(n,size,m,c,d,Core.row_abstract(n,m,d))
    case Q3Parents{}:
      parents_opt(n,size,m,c,d,Core.row_parent(n,m,d))
    case Q3References{}:
      references_opt(n,size,m,c,d,Core.row_target(n,m,d))
    case Q3Keys{}:
      keys_ref(n,size,m,c,d,Core.row_ref(n,m,d))
    case Q3Multiplicities{}:
      mult_opt(n,size,m,c,d,Core.row_parent(n,m,d))
    case Q3Groups{}:
      groups_flag(n,size,m,c,d,Core.row_abstract(n,m,d))
    case Q3DeclDisjoint{}:
      all_q1_decl(n,size,m,c,Q1DeclDisjE{d})

def vec_q3_decl(+k: Nat, +n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +q: Q3Decl, +ds: Finite.Vec(Index.At(n),k)) -> Finite.Vec(Bool,k):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match ds:
        case Finite.Cell{d,dt}:
          Finite.Cell{eval_q3_decl(n,size,m,c,q,d),vec_q3_decl(p,n,size,m,c,q,dt)}

def all_q3_decl(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +q: Q3Decl) -> Bool:
  Core.vec_all_true(n,vec_q3_decl(n,n,size,m,c,q,Core.indices_vec(n)))

# ============================================================================
# Section 2: Ten Individual Clause Checkers
# ============================================================================

# [impl->req~clafer-finite-checker~1]
def check_typed(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>) -> Bool:
  Bool.and(
    all_q3_decl(n,size,m,c,Q3ContainsTyped{}),
    all_q3_decl(n,size,m,c,Q3DerefTyped{}))

# [impl->req~clafer-finite-checker~1]
def check_rooted(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>) -> Bool:
  Bool.and(
    Bool.and(
      Candidate.head_bit(n,size,c,Core.core_root(n,m),Candidate.cand_root(n,size,c)),
      all_q0_obj(n,size,m,c,Q0RootOnly{})),
    Bool.and(
      all_q0_decl(n,size,m,c,Q0RootNotOther{}),
      all_q1_obj(n,size,m,c,Q1RootCover{})))

# [impl->req~clafer-finite-checker~1]
def check_inherits(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>) -> Bool:
  all_q3_decl(n,size,m,c,Q3Inherits{})

# [impl->req~clafer-finite-checker~1]
def check_abstracts(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>) -> Bool:
  all_q3_decl(n,size,m,c,Q3Abstracts{})

# [impl->req~clafer-finite-checker~1]
def check_parents(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>) -> Bool:
  all_q3_decl(n,size,m,c,Q3Parents{})

# [impl->req~clafer-finite-checker~1]
def check_references(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>) -> Bool:
  all_q3_decl(n,size,m,c,Q3References{})

# [impl->req~clafer-finite-checker~1]
def check_keys(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>) -> Bool:
  all_q3_decl(n,size,m,c,Q3Keys{})

# [impl->req~clafer-finite-checker~1]
def check_multiplicities(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>) -> Bool:
  all_q3_decl(n,size,m,c,Q3Multiplicities{})

# [impl->req~clafer-finite-checker~1]
def check_groups(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>) -> Bool:
  all_q3_decl(n,size,m,c,Q3Groups{})

# [impl->req~clafer-finite-checker~1]
def check_declaration_disjoint(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>) -> Bool:
  all_q3_decl(n,size,m,c,Q3DeclDisjoint{})

# ============================================================================
# Section 3: Main Occurrence Checker, Two Mutants & Single-Site Mutation Target
# ============================================================================

# [impl->req~clafer-finite-checker~1]
def check_occ(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>) -> Bool:
  Bool.and(check_typed(n,size,m,c),
  Bool.and(check_rooted(n,size,m,c),
  Bool.and(check_inherits(n,size,m,c),
  Bool.and(check_abstracts(n,size,m,c),
  Bool.and(check_parents(n,size,m,c),
  Bool.and(check_references(n,size,m,c),
  Bool.and(check_keys(n,size,m,c),
  Bool.and(check_multiplicities(n,size,m,c),
  Bool.and(check_groups(n,size,m,c),
           check_declaration_disjoint(n,size,m,c))))))))))

# Mutant 1 (Examples.collapseMutant): count distinct dereferenced targets for non-basic references.
def collapsed_link_flags(+k: Nat, +n: Nat, +size: Nat, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), +p: Index.At(size), +t: Index.At(size),
    +ys: Finite.Vec(Index.At(size),k)) -> Finite.Vec(Bool,k):
  match k:
    case 0n: Unit{}
    case 1n+q:
      match ys:
        case Finite.Cell{y,yt}:
          Finite.Cell{
            Bool.and(Candidate.contains_bit(n,size,c,d,p,y),Candidate.deref_bit(n,size,c,d,y,t)),
            collapsed_link_flags(q,n,size,c,d,p,t,yt)}

def collapsed_has_target(+n: Nat, +size: Nat, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), +p: Index.At(size), +t: Index.At(size)) -> Bool:
  Core.vec_any_true(size,collapsed_link_flags(size,n,size,c,d,p,t,Core.indices_vec(size)))

def collapsed_target_flags(+k: Nat, +n: Nat, +size: Nat, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), +p: Index.At(size), +ts: Finite.Vec(Index.At(size),k)) -> Finite.Vec(Bool,k):
  match k:
    case 0n: Unit{}
    case 1n+q:
      match ts:
        case Finite.Cell{t,tt}:
          Finite.Cell{
            collapsed_has_target(n,size,c,d,p,t),
            collapsed_target_flags(q,n,size,c,d,p,tt)}

def collapsed_target_count(+n: Nat, +size: Nat, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), +p: Index.At(size)) -> Nat:
  Count.count_true(size,collapsed_target_flags(size,n,size,c,d,p,Core.indices_vec(size)))

def collapsed_count_select(+n: Nat, +size: Nat, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), +p: Index.At(size), is_basic: Bool) -> Nat:
  match is_basic:
    case True{}: Count.contains_count(n,size,c,d,p)
    case False{}: collapsed_target_count(n,size,c,d,p)

def collapsed_mult_obj_vec(+k: Nat, +n: Nat, +size: Nat, +m: Core.Core<n>,
    +c: Candidate.Candidate<n,size>, +d: Index.At(n), +par_d: Index.At(n),
    +ps: Finite.Vec(Index.At(size),k)) -> Finite.Vec(Bool,k):
  match k:
    case 0n: Unit{}
    case 1n+q:
      match ps:
        case Finite.Cell{p,pt}:
          Finite.Cell{
            DecideWF.imp_bool(
              Candidate.head_bit(n,size,c,par_d,p),
              Count.count_in_range_bool(Core.row_mult(n,m,d),
                collapsed_count_select(n,size,c,d,p,Core.ref_is_basic(n,Core.row_ref(n,m,d))))),
            collapsed_mult_obj_vec(q,n,size,m,c,d,par_d,pt)}

def collapsed_mult_opt(+n: Nat, +size: Nat, +m: Core.Core<n>,
    +c: Candidate.Candidate<n,size>, +d: Index.At(n), par_opt: Maybe<&2,Index.At(n)>) -> Bool:
  match par_opt:
    case None{}: True{}
    case Some{par_d}:
      Core.vec_all_true(size,
        collapsed_mult_obj_vec(size,n,size,m,c,d,par_d,Core.indices_vec(size)))

def collapsed_mult_decl_vec(+k: Nat, +n: Nat, +size: Nat, +m: Core.Core<n>,
    +c: Candidate.Candidate<n,size>, +ds: Finite.Vec(Index.At(n),k)) -> Finite.Vec(Bool,k):
  match k:
    case 0n: Unit{}
    case 1n+q:
      match ds:
        case Finite.Cell{d,dt}:
          Finite.Cell{
            collapsed_mult_opt(n,size,m,c,d,Core.row_parent(n,m,d)),
            collapsed_mult_decl_vec(q,n,size,m,c,dt)}

def check_multiplicities_collapsed(+n: Nat, +size: Nat, +m: Core.Core<n>,
    +c: Candidate.Candidate<n,size>) -> Bool:
  Core.vec_all_true(n,collapsed_mult_decl_vec(n,n,size,m,c,Core.indices_vec(n)))

def check_collapsed(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>) -> Bool:
  Bool.and(check_typed(n,size,m,c),
  Bool.and(check_rooted(n,size,m,c),
  Bool.and(check_inherits(n,size,m,c),
  Bool.and(check_abstracts(n,size,m,c),
  Bool.and(check_parents(n,size,m,c),
  Bool.and(check_references(n,size,m,c),
  Bool.and(check_keys(n,size,m,c),
  Bool.and(check_multiplicities_collapsed(n,size,m,c),
  Bool.and(check_groups(n,size,m,c),
           check_declaration_disjoint(n,size,m,c))))))))))

# Mutant 2 (Examples.upperBoundMutant): drop finite upper bounds on row_mult.
def drop_upper(r: Builtin.Range) -> Builtin.Range:
  match r:
    case Builtin.Range{lo,hi}: Builtin.Range{lo,Builtin.Unbounded{}}

def ub_mutant_obj_vec(+k: Nat, +n: Nat, +size: Nat, +m: Core.Core<n>,
    +c: Candidate.Candidate<n,size>, +d: Index.At(n), +par_d: Index.At(n),
    +ps: Finite.Vec(Index.At(size),k)) -> Finite.Vec(Bool,k):
  match k:
    case 0n: Unit{}
    case 1n+q:
      match ps:
        case Finite.Cell{p,pt}:
          Finite.Cell{
            DecideWF.imp_bool(
              Candidate.head_bit(n,size,c,par_d,p),
              Count.count_in_range_bool(drop_upper(Core.row_mult(n,m,d)),
                Count.contains_count(n,size,c,d,p))),
            ub_mutant_obj_vec(q,n,size,m,c,d,par_d,pt)}

def ub_mutant_opt(+n: Nat, +size: Nat, +m: Core.Core<n>,
    +c: Candidate.Candidate<n,size>, +d: Index.At(n), par_opt: Maybe<&2,Index.At(n)>) -> Bool:
  match par_opt:
    case None{}: True{}
    case Some{par_d}:
      Core.vec_all_true(size,
        ub_mutant_obj_vec(size,n,size,m,c,d,par_d,Core.indices_vec(size)))

def ub_mutant_decl_vec(+k: Nat, +n: Nat, +size: Nat, +m: Core.Core<n>,
    +c: Candidate.Candidate<n,size>, +ds: Finite.Vec(Index.At(n),k)) -> Finite.Vec(Bool,k):
  match k:
    case 0n: Unit{}
    case 1n+q:
      match ds:
        case Finite.Cell{d,dt}:
          Finite.Cell{
            ub_mutant_opt(n,size,m,c,d,Core.row_parent(n,m,d)),
            ub_mutant_decl_vec(q,n,size,m,c,dt)}

def check_multiplicities_upper_bound_mutant(+n: Nat, +size: Nat, +m: Core.Core<n>,
    +c: Candidate.Candidate<n,size>) -> Bool:
  Core.vec_all_true(n,ub_mutant_decl_vec(n,n,size,m,c,Core.indices_vec(n)))

def check_upper_bound_mutant(+n: Nat, +size: Nat, +m: Core.Core<n>,
    +c: Candidate.Candidate<n,size>) -> Bool:
  Bool.and(check_typed(n,size,m,c),
  Bool.and(check_rooted(n,size,m,c),
  Bool.and(check_inherits(n,size,m,c),
  Bool.and(check_abstracts(n,size,m,c),
  Bool.and(check_parents(n,size,m,c),
  Bool.and(check_references(n,size,m,c),
  Bool.and(check_keys(n,size,m,c),
  Bool.and(check_multiplicities_upper_bound_mutant(n,size,m,c),
  Bool.and(check_groups(n,size,m,c),
           check_declaration_disjoint(n,size,m,c))))))))))

# [impl->req~clafer-finite-checker~1]
def check(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>) -> Bool:
  check_occ(n,size,m,c)

# ============================================================================
# Section 4: Diagnostic Predicate Tags (ImportMain.failedPredicates Order)
# ============================================================================

# [impl->req~clafer-finite-checker~1]
type PredicateTag is Data:
  Typed{}
  Rooted{}
  Inherits{}
  DeclarationDisjoint{}
  Abstracts{}
  Parents{}
  References{}
  Keys{}
  Multiplicities{}
  Groups{}

def prepend_if_false(+passed: Bool, +tag: PredicateTag, rest: List<&2,PredicateTag>) ->
    List<&2,PredicateTag>:
  match passed:
    case True{}: rest
    case False{}: tag <> rest

# [impl->req~clafer-finite-checker~1]
def failed_predicates(+n: Nat, +size: Nat, +m: Core.Core<n>,
    +c: Candidate.Candidate<n,size>) -> List<&2,PredicateTag>:
  prepend_if_false(check_typed(n,size,m,c),Typed{},
  prepend_if_false(check_rooted(n,size,m,c),Rooted{},
  prepend_if_false(check_inherits(n,size,m,c),Inherits{},
  prepend_if_false(check_declaration_disjoint(n,size,m,c),DeclarationDisjoint{},
  prepend_if_false(check_abstracts(n,size,m,c),Abstracts{},
  prepend_if_false(check_parents(n,size,m,c),Parents{},
  prepend_if_false(check_references(n,size,m,c),References{},
  prepend_if_false(check_keys(n,size,m,c),Keys{},
  prepend_if_false(check_multiplicities(n,size,m,c),Multiplicities{},
  prepend_if_false(check_groups(n,size,m,c),Groups{},[]))))))))))
