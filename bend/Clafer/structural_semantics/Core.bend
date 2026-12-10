import Base
import ../compile_structure/Lookup.bend as Lookup
import ../compile_structure/Input.bend as CompileInput
import ../compile_structure/Family.bend as CompileFamily
import ../compile_structure/DecideWF.bend as DecideWF
import ../syntax/Context.bend as Context
import ../syntax/Data.bend as Syntax
import ../syntax/Defaults.bend as Defaults
import ../syntax/Kinds.bend as Kinds
import ../syntax/Lists.bend as Lists
import ../syntax/Traversal.bend as Traversal
import ../validity/Occurrence.bend as Occurrence
import ../validity/Facts.bend as Facts
import ../validity/Rank.bend as ValRank
import ../validity/WellFormed.bend as AstWF
import ../validity/Project.bend as Project
import ../shape/Recipe.bend as Recipe
import ../mcs_family/Reference.bend as FamilyRef
import ../mcs_family/Family.bend as Family
import ../mcs_family/Rank.bend as FamRank
import ../mcs_family/WellFormed.bend as FamWF
import ../mcs_family/Roles.bend as Roles
import ../mcs_family/Canonical.bend as Canonical
import ../../FormalCD/structure/Name.bend as Name
import ../../DPGraph/multiplicity/Finite.bend as Finite
import ../../DPGraph/navigation/FiniteOrder.bend as Order
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Builtin

# SoSyM §§5.3–5.5, §§6.2.2–6.2.5 and Appendix 5: finite effective core,
# guarded S-fragment support, bounded super ancestry, and Compile erasure.

# Indexed finite product for affine-safe single-pass elimination (Reachability).
def AllIndex(n: Nat, -P: Index.At(n) -> Type) -> Type:
  match n:
    case 0n: Unit
    case 1n+p: P(Index.ZeroIndex{}) & AllIndex(p,i => P(Index.NextIndex{i}))

def all_at(+n: Nat, -P: Index.At(n) -> Type, tab: AllIndex(n,P), +i: Index.At(n)) -> P(i):
  match n:
    case 0n: Index.absurd(P(i),i)
    case 1n+p:
      match tab:
        case (hd,tl):
          match i:
            case Index.ZeroIndex{}: hd
            case Index.NextIndex{j}: all_at(p,k => P(Index.NextIndex{k}),tl,j)

def split_at_step(+q: Nat, -P: Index.At(2n+q) -> Type,
    -pivot: Index.At(1n+q),
    hd: P(Index.ZeroIndex{}),
    rec: P(Index.NextIndex{pivot}) & AllIndex(q,j => P(Index.NextIndex{Finite.skip(q,pivot,j)}))) ->
    P(Index.NextIndex{pivot}) & AllIndex(1n+q,j => P(Finite.skip(1n+q,Index.NextIndex{pivot},j))):
  match rec:
    case (chosen,rest): (chosen,(hd,rest))

def split_at(+p: Nat, -P: Index.At(1n+p) -> Type,
    tab: AllIndex(1n+p,P), +pivot: Index.At(1n+p)) ->
    P(pivot) & AllIndex(p,j => P(Finite.skip(p,pivot,j))):
  match p:
    case 0n:
      match tab:
        case (hd,tl):
          match pivot:
            case Index.ZeroIndex{}: (hd,Unit{})
            case Index.NextIndex{bad}: Index.absurd(P(pivot) & Unit,bad)
    case 1n+q:
      match tab:
        case (hd,tl):
          match pivot:
            case Index.ZeroIndex{}: (hd,tl)
            case Index.NextIndex{sub_piv}:
              split_at_step(q,P,sub_piv,hd,split_at(q,k => P(Index.NextIndex{k}),tl,sub_piv))

# Finite index vector enumeration and boolean vector reflection engine.
def next_all_vec(+m: Nat, +k: Nat, xs: Finite.Vec(Index.At(m),k)) -> Finite.Vec(Index.At(1n+m),k):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match xs:
        case Finite.Cell{h,t}: Finite.Cell{Index.next(m,h),next_all_vec(m,p,t)}

def get_next_all_vec(+m: Nat, +k: Nat, +xs: Finite.Vec(Index.At(m),k), +i: Index.At(k)) ->
    {Finite.get(Index.At(1n+m),k,next_all_vec(m,k,xs),i) == Index.next(m,Finite.get(Index.At(m),k,xs,i)) : Index.At(1n+m)}:
  match k:
    case 0n:
      Index.absurd({Finite.get(Index.At(1n+m),0n,next_all_vec(m,0n,xs),i) == Index.next(m,Finite.get(Index.At(m),0n,xs,i)) : Index.At(1n+m)},i)
    case 1n+p:
      match xs:
        case Finite.Cell{h,t}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{j}: get_next_all_vec(m,p,t,j)

def indices_vec(+n: Nat) -> Finite.Vec(Index.At(n),n):
  match n:
    case 0n: Unit{}
    case 1n+p: Finite.Cell{Index.ZeroIndex{},next_all_vec(p,p,indices_vec(p))}

def get_indices_vec(+n: Nat, +i: Index.At(n)) ->
    {Finite.get(Index.At(n),n,indices_vec(n),i) == i : Index.At(n)}:
  match n:
    case 0n: Index.absurd({Finite.get(Index.At(0n),0n,indices_vec(0n),i) == i : Index.At(0n)},i)
    case 1n+p:
      match i:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{j}:
          Equal.trans(Index.At(1n+p),
            Finite.get(Index.At(1n+p),p,next_all_vec(p,p,indices_vec(p)),j),
            Index.next(p,Finite.get(Index.At(p),p,indices_vec(p),j)),
            Index.NextIndex{j},
            get_next_all_vec(p,p,indices_vec(p),j),
            Equal.cong(Index.At(p),Index.At(1n+p),Index.next(p),Finite.get(Index.At(p),p,indices_vec(p),j),j,get_indices_vec(p,j)))

def vec_all_true(+n: Nat, +flags: Finite.Vec(Bool,n)) -> Bool:
  match n:
    case 0n: True{}
    case 1n+p:
      match flags:
        case Finite.Cell{h,t}: Bool.and(h,vec_all_true(p,t))

def vec_all_at(+n: Nat, +flags: Finite.Vec(Bool,n),
    +hok: {vec_all_true(n,flags) == True{} : Bool}, +i: Index.At(n)) ->
    {Finite.get(Bool,n,flags,i) == True{} : Bool}:
  match n:
    case 0n: Index.absurd({Finite.get(Bool,0n,flags,i) == True{} : Bool},i)
    case 1n+p:
      match flags:
        case Finite.Cell{h,t}:
          match i:
            case Index.ZeroIndex{}: Lookup.and_left(h,vec_all_true(p,t),hok)
            case Index.NextIndex{j}: vec_all_at(p,t,Lookup.and_right(h,vec_all_true(p,t),hok),j)

type VecBad<-n: Nat, -flags: Finite.Vec(Bool,n)> is Data:
  VecBad{
    +idx: Index.At(n),
    +bad: {Finite.get(Bool,n,flags,idx) == False{} : Bool}
  }

def vec_decide_step(+p: Nat, +h: Bool, +t: Finite.Vec(Bool,p), +b: Bool,
    hb: {h == b : Bool},
    rec: Either<&2,&2,{vec_all_true(p,t) == True{} : Bool},VecBad<p,t>>) ->
    Either<&2,&2,{vec_all_true(1n+p,Finite.Cell{h,t}) == True{} : Bool},VecBad<1n+p,Finite.Cell{h,t}>>:
  match b:
    case False{}: Inr{VecBad{Index.ZeroIndex{},hb}}
    case True{}:
      match rec:
        case Inl{ok_t}: Inl{Lookup.and_join(h,vec_all_true(p,t),hb,ok_t)}
        case Inr{VecBad{j,hj}}: Inr{VecBad{Index.NextIndex{j},hj}}

def vec_decide_all(+n: Nat, +flags: Finite.Vec(Bool,n)) ->
    Either<&2,&2,{vec_all_true(n,flags) == True{} : Bool},VecBad<n,flags>>:
  match n:
    case 0n: Inl{{==}}
    case 1n+p:
      match flags:
        case Finite.Cell{h,t}:
          vec_decide_step(p,h,t,h,{==},vec_decide_all(p,t))

def vec_certify_use(+n: Nat, +flags: Finite.Vec(Bool,n),
    dec: Either<&2,&2,{vec_all_true(n,flags) == True{} : Bool},VecBad<n,flags>>,
    refute: @+i: Index.At(n) -> {Finite.get(Bool,n,flags,i) == False{} : Bool} -> Empty) ->
    {vec_all_true(n,flags) == True{} : Bool}:
  match dec:
    case Inl{ok}: ok
    case Inr{VecBad{idx,bad}}:
      Index.absurd({vec_all_true(n,flags) == True{} : Bool},refute(idx,bad))

def vec_certify_all(+n: Nat, +flags: Finite.Vec(Bool,n),
    refute: @+i: Index.At(n) -> {Finite.get(Bool,n,flags,i) == False{} : Bool} -> Empty) ->
    {vec_all_true(n,flags) == True{} : Bool}:
  vec_certify_use(n,flags,vec_decide_all(n,flags),refute)

def vec_any_true(+n: Nat, +flags: Finite.Vec(Bool,n)) -> Bool:
  match n:
    case 0n: False{}
    case 1n+p:
      match flags:
        case Finite.Cell{h,t}: Bool.or(h,vec_any_true(p,t))

type VecGood<-n: Nat, -flags: Finite.Vec(Bool,n)> is Data:
  VecGood{
    +idx: Index.At(n),
    +good: {Finite.get(Bool,n,flags,idx) == True{} : Bool}
  }

def vec_any_step(+p: Nat, +h: Bool, +t: Finite.Vec(Bool,p), +b: Bool,
    hb: {h == b : Bool},
    hok: {Bool.or(h,vec_any_true(p,t)) == True{} : Bool}) ->
    Either<&2,&2,{h == True{} : Bool},{vec_any_true(p,t) == True{} : Bool}>:
  match b:
    case True{}: Inl{hb}
    case False{}:
      Inr{Equal.trans(Bool,vec_any_true(p,t),Bool.or(h,vec_any_true(p,t)),True{},
        Equal.cong(Bool,Bool,x => Bool.or(x,vec_any_true(p,t)),False{},h,Equal.sym(Bool,h,False{},hb)),
        hok)}

def vec_any_lift(+p: Nat, +h: Bool, +t: Finite.Vec(Bool,p),
    sub: VecGood<p,t>) -> VecGood<1n+p,Finite.Cell{h,t}>:
  match sub:
    case VecGood{j,hj}: VecGood{Index.NextIndex{j},hj}

def vec_any_use(+p: Nat, +h: Bool, +t: Finite.Vec(Bool,p),
    step: Either<&2,&2,{h == True{} : Bool},{vec_any_true(p,t) == True{} : Bool}>,
    rec: {vec_any_true(p,t) == True{} : Bool} -> VecGood<p,t>) ->
    VecGood<1n+p,Finite.Cell{h,t}>:
  match step:
    case Inl{hh}: VecGood{Index.ZeroIndex{},hh}
    case Inr{ht}: vec_any_lift(p,h,t,rec(ht))

def vec_any_witness(+n: Nat, +flags: Finite.Vec(Bool,n),
    +hok: {vec_any_true(n,flags) == True{} : Bool}) -> VecGood<n,flags>:
  match n:
    case 0n: Index.absurd(VecGood<0n,flags>,Logic.false_true(hok))
    case 1n+p:
      match flags:
        case Finite.Cell{h,t}:
          vec_any_use(p,h,t,vec_any_step(p,h,t,h,{==},hok),ht => vec_any_witness(p,t,ht))

def or_left_true(-a: Bool, -b: Bool, ha: {a == True{} : Bool}) -> {Bool.or(a,b) == True{} : Bool}:
  %Equal.sym(Bool,a,True{},ha) : {Bool.or(_,b) == True{} : Bool}
  {==}

def or_right_true(+a: Bool, -b: Bool, hb: {b == True{} : Bool}) -> {Bool.or(a,b) == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: hb

def vec_any_complete(+n: Nat, +flags: Finite.Vec(Bool,n), +i: Index.At(n),
    +hi: {Finite.get(Bool,n,flags,i) == True{} : Bool}) ->
    {vec_any_true(n,flags) == True{} : Bool}:
  match n:
    case 0n: Index.absurd({False{} == True{} : Bool},i)
    case 1n+p:
      match flags:
        case Finite.Cell{h,t}:
          match i:
            case Index.ZeroIndex{}: or_left_true(h,vec_any_true(p,t),hi)
            case Index.NextIndex{j}: or_right_true(h,vec_any_true(p,t),vec_any_complete(p,t,j,hi))

def vec_any_false_at(+n: Nat, +flags: Finite.Vec(Bool,n),
    +hfalse: {vec_any_true(n,flags) == False{} : Bool}, +i: Index.At(n),
    +hi: {Finite.get(Bool,n,flags,i) == True{} : Bool}) -> Empty:
  Logic.false_true(Equal.trans(Bool,False{},vec_any_true(n,flags),True{},
    Equal.sym(Bool,vec_any_true(n,flags),False{},hfalse),
    vec_any_complete(n,flags,i,hi)))

# Index, Option<Index> and Reference equality helpers.
def idx_eq(+n: Nat, +a: Index.At(n), +b: Index.At(n)) -> Bool:
  Nat.is_eq(Index.value(n,a),Index.value(n,b))

def idx_eq_refl(+n: Nat, +a: Index.At(n)) -> {idx_eq(n,a,a) == True{} : Bool}:
  Facts.eq_refl(Index.value(n,a))

def idx_eq_complete(+n: Nat, +a: Index.At(n), +b: Index.At(n),
    same: {a == b : Index.At(n)}) -> {idx_eq(n,a,b) == True{} : Bool}:
  Facts.eq_complete(Index.value(n,a),Index.value(n,b),
    Equal.cong(Index.At(n),Nat,Index.value(n),a,b,same),
    Facts.eq_refl(Index.value(n,a)))

def idx_eq_sound(+n: Nat, +a: Index.At(n), +b: Index.At(n),
    h: {idx_eq(n,a,b) == True{} : Bool}) -> {a == b : Index.At(n)}:
  Finite.index_value_injective(n,a,b,Facts.eq_sound(Index.value(n,a),Index.value(n,b),h))

def opt_idx_eq(+n: Nat, a: Maybe<&2,Index.At(n)>, b: Maybe<&2,Index.At(n)>) -> Bool:
  match a:
    case None{}:
      match b:
        case None{}: True{}
        case Some{y}: False{}
    case Some{x}:
      match b:
        case None{}: False{}
        case Some{y}: idx_eq(n,x,y)

def opt_idx_eq_refl(+n: Nat, +a: Maybe<&2,Index.At(n)>) -> {opt_idx_eq(n,a,a) == True{} : Bool}:
  match a:
    case None{}: {==}
    case Some{x}: idx_eq_refl(n,x)

def opt_idx_eq_complete(+n: Nat, +a: Maybe<&2,Index.At(n)>, -b: Maybe<&2,Index.At(n)>,
    same: {a == b : Maybe<&2,Index.At(n)>}) -> {opt_idx_eq(n,a,b) == True{} : Bool}:
  %same : {opt_idx_eq(n,a,_) == True{} : Bool}
  opt_idx_eq_refl(n,a)

def opt_idx_eq_sound(+n: Nat, +a: Maybe<&2,Index.At(n)>, +b: Maybe<&2,Index.At(n)>,
    h: {opt_idx_eq(n,a,b) == True{} : Bool}) -> {a == b : Maybe<&2,Index.At(n)>}:
  match a:
    case None{}:
      match b:
        case None{}: {==}
        case Some{y}: Index.absurd({None{} == Some{y} : Maybe<&2,Index.At(n)>},Logic.false_true(h))
    case Some{x}:
      match b:
        case None{}: Index.absurd({Some{x} == None{} : Maybe<&2,Index.At(n)>},Logic.false_true(h))
        case Some{y}:
          Equal.cong(Index.At(n),Maybe<&2,Index.At(n)>,z => Some{z},x,y,idx_eq_sound(n,x,y,h))

def is_none_idx(-n: Nat, o: Maybe<&2,Index.At(n)>) -> Bool:
  match o:
    case None{}: True{}
    case Some{x}: False{}

def is_none_idx_sound(+n: Nat, +o: Maybe<&2,Index.At(n)>,
    h: {is_none_idx(n,o) == True{} : Bool}) -> {o == None{} : Maybe<&2,Index.At(n)>}:
  match o:
    case None{}: {==}
    case Some{x}: Index.absurd({Some{x} == None{} : Maybe<&2,Index.At(n)>},Logic.false_true(h))

def is_none_idx_complete(-n: Nat, -o: Maybe<&2,Index.At(n)>,
    h: {o == None{} : Maybe<&2,Index.At(n)>}) -> {is_none_idx(n,o) == True{} : Bool}:
  Equal.cong(Maybe<&2,Index.At(n)>,Bool,is_none_idx(n),o,None{},h)

def not_true_to_false(+b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}: {==}
    case True{}: Index.absurd({True{} == False{} : Bool},Logic.false_true(h))

def ref_is_basic(-n: Nat, r: FamilyRef.Reference<Index.At(n)>) -> Bool:
  match r:
    case FamilyRef.Basic{}: True{}
    case FamilyRef.Set{t}: False{}
    case FamilyRef.Bag{t}: False{}

def ref_is_basic_sound(+n: Nat, +r: FamilyRef.Reference<Index.At(n)>,
    h: {ref_is_basic(n,r) == True{} : Bool}) ->
    {r == FamilyRef.Basic{} : FamilyRef.Reference<Index.At(n)>}:
  match r:
    case FamilyRef.Basic{}: {==}
    case FamilyRef.Set{t}:
      Index.absurd({FamilyRef.Set{t} == FamilyRef.Basic{} : FamilyRef.Reference<Index.At(n)>},Logic.false_true(h))
    case FamilyRef.Bag{t}:
      Index.absurd({FamilyRef.Bag{t} == FamilyRef.Basic{} : FamilyRef.Reference<Index.At(n)>},Logic.false_true(h))

def ref_is_basic_complete(-n: Nat, -r: FamilyRef.Reference<Index.At(n)>,
    h: {r == FamilyRef.Basic{} : FamilyRef.Reference<Index.At(n)>}) ->
    {ref_is_basic(n,r) == True{} : Bool}:
  Equal.cong(FamilyRef.Reference<Index.At(n)>,Bool,ref_is_basic(n),r,FamilyRef.Basic{},h)

def le_to_bool(+a: Nat, +b: Nat, h: Order.LE(a,b)) -> {DecideWF.is_le_nat(a,b) == True{} : Bool}:
  match a:
    case 0n: {==}
    case 1n+p:
      match b:
        case 0n: Index.absurd({False{} == True{} : Bool},h)
        case 1n+q: le_to_bool(p,q,h)

def valid_range_to_bool(+r: Builtin.Range, h: Defaults.ValidRange(r)) ->
    {DecideWF.valid_range_bool(r) == True{} : Bool}:
  match r:
    case Builtin.Range{lo,hi}:
      match hi:
        case Builtin.Finite{n}: le_to_bool(lo,n,h)
        case Builtin.Unbounded{}: {==}

def le_trans(+a: Nat, +b: Nat, +c: Nat, hab: Order.LE(a,b), hbc: Order.LE(b,c)) -> Order.LE(a,c):
  match a:
    case 0n: Unit{}
    case 1n+pa:
      match b:
        case 0n: Index.absurd(Order.LE(1n+pa,c),hab)
        case 1n+pb:
          match c:
            case 0n: Index.absurd(Empty,hbc)
            case 1n+pc: le_trans(pa,pb,pc,hab,hbc)

def le_step_right(+a: Nat, +b: Nat, hab: Order.LE(a,b)) -> Order.LE(a,1n+b):
  match a:
    case 0n: Unit{}
    case 1n+pa:
      match b:
        case 0n: Index.absurd(Order.LE(1n+pa,1n),hab)
        case 1n+pb: le_step_right(pa,pb,hab)

# EffectiveCore<n>: pure copyable Data matching Clafer.Semantics.EffectiveCore n.
# [impl->req~clafer-effective-core~1]
type Core<-n: Nat> is Data:
  Core{
    +root: Index.At(n),
    +rows: Finite.Vec(Family.Row<Index.At(n)>,n),
    +ids: Finite.Vec(Context.DeclId,n),
    +groups: Finite.Vec(Builtin.Range,n)
  }

def core_root(-n: Nat, m: Core<n>) -> Index.At(n):
  match m:
    case Core{r,rows,ids,groups}: r

def core_rows(-n: Nat, m: Core<n>) -> Finite.Vec(Family.Row<Index.At(n)>,n):
  match m:
    case Core{r,rows,ids,groups}: rows

def core_ids(-n: Nat, m: Core<n>) -> Finite.Vec(Context.DeclId,n):
  match m:
    case Core{r,rows,ids,groups}: ids

def core_groups(-n: Nat, m: Core<n>) -> Finite.Vec(Builtin.Range,n):
  match m:
    case Core{r,rows,ids,groups}: groups

def row_at(+n: Nat, +m: Core<n>, +d: Index.At(n)) -> Family.Row<Index.At(n)>:
  Finite.get(Family.Row<Index.At(n)>,n,core_rows(n,m),d)

def id_at(+n: Nat, +m: Core<n>, +d: Index.At(n)) -> Context.DeclId:
  Finite.get(Context.DeclId,n,core_ids(n,m),d)

def group_at(+n: Nat, +m: Core<n>, +d: Index.At(n)) -> Builtin.Range:
  Finite.get(Builtin.Range,n,core_groups(n,m),d)

def row_parent(+n: Nat, +m: Core<n>, +d: Index.At(n)) -> Maybe<&2,Index.At(n)>:
  Family.parent(Index.At(n),row_at(n,m,d))

def row_ref(+n: Nat, +m: Core<n>, +d: Index.At(n)) -> FamilyRef.Reference<Index.At(n)>:
  Family.reference(Index.At(n),row_at(n,m,d))

def row_super(+n: Nat, +m: Core<n>, +d: Index.At(n)) -> Maybe<&2,Index.At(n)>:
  Family.super(Index.At(n),row_at(n,m,d))

def row_origin(+n: Nat, +m: Core<n>, +d: Index.At(n)) -> Syntax.Origin:
  Family.origin(Index.At(n),row_at(n,m,d))

def row_abstract(+n: Nat, +m: Core<n>, +d: Index.At(n)) -> Bool:
  Family.abstract(Index.At(n),row_at(n,m,d))

def row_name(+n: Nat, +m: Core<n>, +d: Index.At(n)) -> Name.Name:
  Family.name(Index.At(n),row_at(n,m,d))

def row_mult(+n: Nat, +m: Core<n>, +d: Index.At(n)) -> Builtin.Range:
  Family.multiplicity(Index.At(n),row_at(n,m,d))

def row_shape(+n: Nat, +m: Core<n>, +d: Index.At(n)) -> Recipe.Code:
  Family.shape(Index.At(n),row_at(n,m,d))

def row_target(+n: Nat, +m: Core<n>, +d: Index.At(n)) -> Maybe<&2,Index.At(n)>:
  FamilyRef.target(Index.At(n),row_ref(n,m,d))

def row_fn(+n: Nat, +m: Core<n>, d: Index.At(n)) -> Family.Row<Index.At(n)>:
  row_at(n,m,d)

def rank_fn(+n: Nat, +rs: Finite.Vec(Nat,n), c: Index.At(n)) -> Nat:
  Finite.get(Nat,n,rs,c)

def core_family(+n: Nat, +m: Core<n>) -> Family.Code<Index.At(n)>:
  Family.Code{core_root(n,m),Fn.Code{row_fn(n,m)}}

def core_live(+n: Nat, +m: Core<n>) -> Family.Live(Index.At(n),core_family(n,m)):
  d => (row_at(n,m,d),{==})

def core_roles(+n: Nat, +m: Core<n>) ->
    Roles.Code<Index.At(n),Index.At(n),core_family(n,m)>:
  Canonical.code(Index.At(n),core_family(n,m))

def core_endpoints(+n: Nat, +m: Core<n>) ->
    Roles.Endpoints(Index.At(n),Index.At(n),core_family(n,m),core_roles(n,m)):
  Canonical.endpoints(Index.At(n),core_family(n,m),
    core_live(n,m),core_live(n,m),core_live(n,m),core_live(n,m))

# Declaration ancestry (SoSyM §5.5 / Appendix 5 and #87).
# Unindexed SuperWalk<n> keeps all recursion strictly decreasing on the walk argument.
type SuperWalk<-n: Nat> is Data:
  WalkEnd{+node: Index.At(n)}
  WalkStep{+node: Index.At(n), +rest: SuperWalk<n>}

def walk_start(-n: Nat, w: SuperWalk<n>) -> Index.At(n):
  match w:
    case WalkEnd{x}: x
    case WalkStep{x,rest}: x

def walk_end(+n: Nat, w: SuperWalk<n>) -> Index.At(n):
  match w:
    case WalkEnd{x}: x
    case WalkStep{x,rest}: walk_end(n,rest)

def walk_len(+n: Nat, w: SuperWalk<n>) -> Nat:
  match w:
    case WalkEnd{x}: 0n
    case WalkStep{x,rest}: 1n+walk_len(n,rest)

def walk_valid_bool(+n: Nat, +m: Core<n>, +w: SuperWalk<n>) -> Bool:
  match w:
    case WalkEnd{x}: True{}
    case WalkStep{x,rest}:
      Bool.and(opt_idx_eq(n,row_super(n,m,x),Some{walk_start(n,rest)}),walk_valid_bool(n,m,rest))

def walk_append(+n: Nat, w1: SuperWalk<n>, w2: SuperWalk<n>) -> SuperWalk<n>:
  match w1:
    case WalkEnd{x}: w2
    case WalkStep{x,r1}: WalkStep{x,walk_append(n,r1,w2)}

def walk_append_start(+n: Nat, +w1: SuperWalk<n>, +w2: SuperWalk<n>,
    hjoin: {walk_end(n,w1) == walk_start(n,w2) : Index.At(n)}) ->
    {walk_start(n,walk_append(n,w1,w2)) == walk_start(n,w1) : Index.At(n)}:
  match w1:
    case WalkEnd{x}: Equal.sym(Index.At(n),x,walk_start(n,w2),hjoin)
    case WalkStep{x,r1}: {==}

def walk_append_end(+n: Nat, +w1: SuperWalk<n>, +w2: SuperWalk<n>) ->
    {walk_end(n,walk_append(n,w1,w2)) == walk_end(n,w2) : Index.At(n)}:
  match w1:
    case WalkEnd{x}: {==}
    case WalkStep{x,r1}: walk_append_end(n,r1,w2)

def walk_append_valid(+n: Nat, +m: Core<n>, +w1: SuperWalk<n>, +w2: SuperWalk<n>,
    +hv1: {walk_valid_bool(n,m,w1) == True{} : Bool},
    +hv2: {walk_valid_bool(n,m,w2) == True{} : Bool},
    +hjoin: {walk_end(n,w1) == walk_start(n,w2) : Index.At(n)}) ->
    {walk_valid_bool(n,m,walk_append(n,w1,w2)) == True{} : Bool}:
  match w1:
    case WalkEnd{x}: hv2
    case WalkStep{x,r1}:
      +hedge1: {opt_idx_eq(n,row_super(n,m,x),Some{walk_start(n,r1)}) == True{} : Bool} =
        Lookup.and_left(opt_idx_eq(n,row_super(n,m,x),Some{walk_start(n,r1)}),walk_valid_bool(n,m,r1),hv1)
      +hvr1: {walk_valid_bool(n,m,r1) == True{} : Bool} =
        Lookup.and_right(opt_idx_eq(n,row_super(n,m,x),Some{walk_start(n,r1)}),walk_valid_bool(n,m,r1),hv1)
      +hstart_eq: {walk_start(n,walk_append(n,r1,w2)) == walk_start(n,r1) : Index.At(n)} =
        walk_append_start(n,r1,w2,hjoin)
      +hedge_app: {opt_idx_eq(n,row_super(n,m,x),Some{walk_start(n,walk_append(n,r1,w2))}) == True{} : Bool} =
        Equal.trans(Bool,
          opt_idx_eq(n,row_super(n,m,x),Some{walk_start(n,walk_append(n,r1,w2))}),
          opt_idx_eq(n,row_super(n,m,x),Some{walk_start(n,r1)}),
          True{},
          Equal.cong(Index.At(n),Bool,z => opt_idx_eq(n,row_super(n,m,x),Some{z}),
            walk_start(n,walk_append(n,r1,w2)),walk_start(n,r1),hstart_eq),
          hedge1)
      Lookup.and_join(
        opt_idx_eq(n,row_super(n,m,x),Some{walk_start(n,walk_append(n,r1,w2))}),
        walk_valid_bool(n,m,walk_append(n,r1,w2)),
        hedge_app,
        walk_append_valid(n,m,r1,w2,hvr1,hv2,hjoin))

# [impl->req~clafer-structural-satisfaction~1]
type Ancestor<-n: Nat, -m: Core<n>, -d: Index.At(n), -e: Index.At(n)> is Data:
  Ancestor{
    +walk: SuperWalk<n>,
    +start_eq: {walk_start(n,walk) == d : Index.At(n)},
    +end_eq: {walk_end(n,walk) == e : Index.At(n)},
    +valid: {walk_valid_bool(n,m,walk) == True{} : Bool}
  }

def ancestor_refl(+n: Nat, +m: Core<n>, +d: Index.At(n)) -> Ancestor<n,m,d,d>:
  Ancestor{WalkEnd{d},{==},{==},{==}}

def ancestor_step(+n: Nat, +m: Core<n>, +d: Index.At(n), +mid: Index.At(n), +e: Index.At(n),
    edge: {row_super(n,m,d) == Some{mid} : Maybe<&2,Index.At(n)>},
    rest: Ancestor<n,m,mid,e>) -> Ancestor<n,m,d,e>:
  match rest:
    case Ancestor{w,hs,he,hv}:
      +w: SuperWalk<n> = w
      +hs_opt: {Some{walk_start(n,w)} == Some{mid} : Maybe<&2,Index.At(n)>} =
        Equal.cong(Index.At(n),Maybe<&2,Index.At(n)>,z => Some{z},walk_start(n,w),mid,hs)
      +hedge_w: {row_super(n,m,d) == Some{walk_start(n,w)} : Maybe<&2,Index.At(n)>} =
        Equal.trans(Maybe<&2,Index.At(n)>,row_super(n,m,d),Some{mid},Some{walk_start(n,w)},
          edge,Equal.sym(Maybe<&2,Index.At(n)>,Some{walk_start(n,w)},Some{mid},hs_opt))
      Ancestor{
        WalkStep{d,w},
        {==},
        he,
        Lookup.and_join(opt_idx_eq(n,row_super(n,m,d),Some{walk_start(n,w)}),walk_valid_bool(n,m,w),
          opt_idx_eq_complete(n,row_super(n,m,d),Some{walk_start(n,w)},hedge_w),hv)
      }

def ancestor_trans(+n: Nat, +m: Core<n>, +a: Index.At(n), +b: Index.At(n), +c: Index.At(n),
    +p1: Ancestor<n,m,a,b>, +p2: Ancestor<n,m,b,c>) -> Ancestor<n,m,a,c>:
  match p1 p2:
    case Ancestor{w1,hs1,he1,hv1} Ancestor{w2,hs2,he2,hv2}:
      +w1: SuperWalk<n> = w1
      +w2: SuperWalk<n> = w2
      +hs1: {walk_start(n,w1) == a : Index.At(n)} = hs1
      +he1: {walk_end(n,w1) == b : Index.At(n)} = he1
      +hv1: {walk_valid_bool(n,m,w1) == True{} : Bool} = hv1
      +hs2: {walk_start(n,w2) == b : Index.At(n)} = hs2
      +he2: {walk_end(n,w2) == c : Index.At(n)} = he2
      +hv2: {walk_valid_bool(n,m,w2) == True{} : Bool} = hv2
      +hjoin: {walk_end(n,w1) == walk_start(n,w2) : Index.At(n)} =
        Equal.trans(Index.At(n),walk_end(n,w1),b,walk_start(n,w2),
          he1,Equal.sym(Index.At(n),walk_start(n,w2),b,hs2))
      Ancestor{
        walk_append(n,w1,w2),
        Equal.trans(Index.At(n),walk_start(n,walk_append(n,w1,w2)),walk_start(n,w1),a,
          walk_append_start(n,w1,w2,hjoin),hs1),
        Equal.trans(Index.At(n),walk_end(n,walk_append(n,w1,w2)),walk_end(n,w2),c,
          walk_append_end(n,w1,w2),he2),
        walk_append_valid(n,m,w1,w2,hv1,hv2,hjoin)
      }

def next(+n: Nat, +m: Core<n>, +d: Index.At(n)) -> Index.At(n):
  FamilyRef.get(Index.At(n),row_super(n,m,d),d)

def iterate_next(+n: Nat, +m: Core<n>, +steps: Nat, +d: Index.At(n)) -> Index.At(n):
  match steps:
    case 0n: d
    case 1n+k: iterate_next(n,m,k,next(n,m,d))

def walk_to_iterate(+n: Nat, +m: Core<n>, +w: SuperWalk<n>,
    +hv: {walk_valid_bool(n,m,w) == True{} : Bool}) ->
    {iterate_next(n,m,walk_len(n,w),walk_start(n,w)) == walk_end(n,w) : Index.At(n)}:
  match w:
    case WalkEnd{x}: {==}
    case WalkStep{x,rest}:
      +x: Index.At(n) = x
      +rest: SuperWalk<n> = rest
      +hedge: {row_super(n,m,x) == Some{walk_start(n,rest)} : Maybe<&2,Index.At(n)>} =
        opt_idx_eq_sound(n,row_super(n,m,x),Some{walk_start(n,rest)},
          Lookup.and_left(opt_idx_eq(n,row_super(n,m,x),Some{walk_start(n,rest)}),walk_valid_bool(n,m,rest),hv))
      +hnext: {next(n,m,x) == walk_start(n,rest) : Index.At(n)} =
        Equal.cong(Maybe<&2,Index.At(n)>,Index.At(n),o => FamilyRef.get(Index.At(n),o,x),
          row_super(n,m,x),Some{walk_start(n,rest)},hedge)
      Equal.trans(Index.At(n),
        iterate_next(n,m,walk_len(n,rest),next(n,m,x)),
        iterate_next(n,m,walk_len(n,rest),walk_start(n,rest)),
        walk_end(n,rest),
        Equal.cong(Index.At(n),Index.At(n),z => iterate_next(n,m,walk_len(n,rest),z),
          next(n,m,x),walk_start(n,rest),hnext),
        walk_to_iterate(n,m,rest,
          Lookup.and_right(opt_idx_eq(n,row_super(n,m,x),Some{walk_start(n,rest)}),walk_valid_bool(n,m,rest),hv)))

def ancestor_to_iterate(+n: Nat, +m: Core<n>, +d: Index.At(n), +e: Index.At(n),
    anc: Ancestor<n,m,d,e>) -> (&k: Nat -> {iterate_next(n,m,k,d) == e : Index.At(n)}):
  match anc:
    case Ancestor{w,hs,he,hv}:
      +w: SuperWalk<n> = w
      +k: Nat = walk_len(n,w)
      (k,
       Equal.trans(Index.At(n),iterate_next(n,m,k,d),iterate_next(n,m,k,walk_start(n,w)),e,
         Equal.cong(Index.At(n),Index.At(n),z => iterate_next(n,m,k,z),
           d,walk_start(n,w),Equal.sym(Index.At(n),walk_start(n,w),d,hs)),
         Equal.trans(Index.At(n),iterate_next(n,m,k,walk_start(n,w)),walk_end(n,w),e,
           walk_to_iterate(n,m,w,hv),he)))

def step_to_ancestor(+n: Nat, +m: Core<n>, +d: Index.At(n), +e: Index.At(n),
    +sup: Maybe<&2,Index.At(n)>, hsup: {row_super(n,m,d) == sup : Maybe<&2,Index.At(n)>},
    rest: Ancestor<n,m,FamilyRef.get(Index.At(n),sup,d),e>) -> Ancestor<n,m,d,e>:
  match sup:
    case None{}: rest
    case Some{mid}: ancestor_step(n,m,d,mid,e,hsup,rest)

def iterate_to_ancestor_at(+n: Nat, +m: Core<n>, +steps: Nat, +d: Index.At(n)) ->
    Ancestor<n,m,d,iterate_next(n,m,steps,d)>:
  match steps:
    case 0n: ancestor_refl(n,m,d)
    case 1n+k:
      step_to_ancestor(n,m,d,iterate_next(n,m,k,next(n,m,d)),
        row_super(n,m,d),{==},iterate_to_ancestor_at(n,m,k,next(n,m,d)))

def iterate_to_ancestor(+n: Nat, +m: Core<n>, +d: Index.At(n), +e: Index.At(n),
    +k: Nat, hk: {iterate_next(n,m,k,d) == e : Index.At(n)}) -> Ancestor<n,m,d,e>:
  %hk : Ancestor<n,m,d,_>
  iterate_to_ancestor_at(n,m,k,d)

# Constructive pigeonhole bound on iterate_next (< n steps even on cyclic raw inputs).
def nat_add(+a: Nat, +b: Nat) -> Nat:
  match a:
    case 0n: b
    case 1n+p: 1n+nat_add(p,b)

def iterate_add(+n: Nat, +m: Core<n>, +a: Nat, +b: Nat, +d: Index.At(n)) ->
    {iterate_next(n,m,nat_add(a,b),d) == iterate_next(n,m,b,iterate_next(n,m,a,d)) : Index.At(n)}:
  match a:
    case 0n: {==}
    case 1n+p: iterate_add(n,m,p,b,next(n,m,d))

def index_of_lt_step(+pk: Nat, +q: Nat,
    sub: &idx: Index.At(q) -> {Index.value(q,idx) == pk : Nat}) ->
    (&idx: Index.At(1n+q) -> {Index.value(1n+q,idx) == 1n+pk : Nat}):
  match sub:
    case (sub_i,hval):
      +sub_i: Index.At(q) = sub_i
      (Index.NextIndex{sub_i},Equal.cong(Nat,Nat,x => 1n+x,Index.value(q,sub_i),pk,hval))

def index_of_lt(+k: Nat, +n: Nat, hlt: Order.LE(1n+k,n)) ->
    (&idx: Index.At(n) -> {Index.value(n,idx) == k : Nat}):
  match k:
    case 0n:
      match n:
        case 0n: Index.absurd(&idx: Index.At(0n) -> {Index.value(0n,idx) == 0n : Nat},hlt)
        case 1n+q: (Index.ZeroIndex{},{==})
    case 1n+pk:
      match n:
        case 0n: Index.absurd(&idx: Index.At(0n) -> {Index.value(0n,idx) == 1n+pk : Nat},hlt)
        case 1n+q: index_of_lt_step(pk,q,index_of_lt(pk,q,hlt))

def nat_sub_step(+pa: Nat, +pb: Nat,
    sub: &diff: Nat -> {nat_add(pa,diff) == pb : Nat}) ->
    (&diff: Nat -> {1n+nat_add(pa,diff) == 1n+pb : Nat}):
  match sub:
    case (diff,hsum):
      +diff: Nat = diff
      (diff,Equal.cong(Nat,Nat,x => 1n+x,nat_add(pa,diff),pb,hsum))

def nat_sub_of_le(+a: Nat, +b: Nat, hle: Order.LE(a,b)) -> (&diff: Nat -> {nat_add(a,diff) == b : Nat}):
  match a:
    case 0n: (b,{==})
    case 1n+pa:
      match b:
        case 0n: Index.absurd(&diff: Nat -> {1n+nat_add(pa,diff) == 0n : Nat},hle)
        case 1n+pb: nat_sub_step(pa,pb,nat_sub_of_le(pa,pb,hle))

def iterates_vec(+n: Nat, +m: Core<n>, +len: Nat, +d: Index.At(n)) -> Finite.Vec(Index.At(n),len):
  match len:
    case 0n: Unit{}
    case 1n+p: Finite.Cell{d,iterates_vec(n,m,p,next(n,m,d))}

def get_iterates_vec(+n: Nat, +m: Core<n>, +len: Nat, +d: Index.At(n), +i: Index.At(len)) ->
    {Finite.get(Index.At(n),len,iterates_vec(n,m,len,d),i) == iterate_next(n,m,Index.value(len,i),d) : Index.At(n)}:
  match len:
    case 0n:
      Index.absurd({Finite.get(Index.At(n),0n,iterates_vec(n,m,0n,d),i) == iterate_next(n,m,Index.value(0n,i),d) : Index.At(n)},i)
    case 1n+p:
      match i:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{j}: get_iterates_vec(n,m,p,next(n,m,d),j)

def index_value_le_pred(+n: Nat, +i: Index.At(1n+n)) -> Order.LE(Index.value(1n+n,i),n):
  match n:
    case 0n:
      match i:
        case Index.ZeroIndex{}: Unit{}
        case Index.NextIndex{bad}: Index.absurd(Order.LE(Index.value(1n,i),0n),bad)
    case 1n+p:
      match i:
        case Index.ZeroIndex{}: Unit{}
        case Index.NextIndex{j}: index_value_le_pred(p,j)

def le_add_compat(+a: Nat, +b: Nat, +c: Nat, hab: Order.LE(a,b)) -> Order.LE(nat_add(a,c),nat_add(b,c)):
  match a:
    case 0n:
      match b:
        case 0n: Order.refl(c)
        case 1n+pb: le_step_right(c,nat_add(pb,c),le_add_compat(0n,pb,c,Unit{}))
    case 1n+pa:
      match b:
        case 0n: Index.absurd(Order.LE(1n+nat_add(pa,c),c),hab)
        case 1n+pb: le_add_compat(pa,pb,c,hab)

def shorten_cycle_use(+n: Nat, +m: Core<n>, +d: Index.At(n), +e: Index.At(n),
    +k: Nat, +a: Nat, +b: Nat,
    hlt_ab: Order.LE(1n+a,b),
    hloop: {iterate_next(n,m,a,d) == iterate_next(n,m,b,d) : Index.At(n)},
    hk: {iterate_next(n,m,k,d) == e : Index.At(n)},
    sub_bk: &diff: Nat -> {nat_add(b,diff) == k : Nat}) ->
    (&k2: Nat -> (Order.LE(1n+k2,k) & {iterate_next(n,m,k2,d) == e : Index.At(n)})):
  match sub_bk:
    case (rem,hbk):
      +rem: Nat = rem
      +hbk: {nat_add(b,rem) == k : Nat} = hbk
      +k2: Nat = nat_add(a,rem)
      +hlt_k2: Order.LE(1n+k2,nat_add(b,rem)) = le_add_compat(1n+a,b,rem,hlt_ab)
      +hlt_k: Order.LE(1n+k2,k) =
        (%hbk : Order.LE(1n+k2,_)
         hlt_k2)
      +hit_k2: {iterate_next(n,m,nat_add(a,rem),d) == iterate_next(n,m,nat_add(b,rem),d) : Index.At(n)} =
        Equal.trans(Index.At(n),
          iterate_next(n,m,nat_add(a,rem),d),
          iterate_next(n,m,rem,iterate_next(n,m,a,d)),
          iterate_next(n,m,nat_add(b,rem),d),
          iterate_add(n,m,a,rem,d),
          Equal.trans(Index.At(n),
            iterate_next(n,m,rem,iterate_next(n,m,a,d)),
            iterate_next(n,m,rem,iterate_next(n,m,b,d)),
            iterate_next(n,m,nat_add(b,rem),d),
            Equal.cong(Index.At(n),Index.At(n),x => iterate_next(n,m,rem,x),
              iterate_next(n,m,a,d),iterate_next(n,m,b,d),hloop),
            Equal.sym(Index.At(n),iterate_next(n,m,nat_add(b,rem),d),iterate_next(n,m,rem,iterate_next(n,m,b,d)),
              iterate_add(n,m,b,rem,d))))
      +hit_brem_k: {iterate_next(n,m,nat_add(b,rem),d) == iterate_next(n,m,k,d) : Index.At(n)} =
        Equal.cong(Nat,Index.At(n),s => iterate_next(n,m,s,d),nat_add(b,rem),k,hbk)
      (k2,(hlt_k,Equal.trans(Index.At(n),iterate_next(n,m,k2,d),iterate_next(n,m,nat_add(b,rem),d),e,
        hit_k2,Equal.trans(Index.At(n),iterate_next(n,m,nat_add(b,rem),d),iterate_next(n,m,k,d),e,hit_brem_k,hk))))

def shorten_cycle(+n: Nat, +m: Core<n>, +d: Index.At(n), +e: Index.At(n),
    +k: Nat, +a: Nat, +b: Nat,
    hlt_ab: Order.LE(1n+a,b), hle_bn: Order.LE(b,n), hle_nk: Order.LE(n,k),
    hloop: {iterate_next(n,m,a,d) == iterate_next(n,m,b,d) : Index.At(n)},
    hk: {iterate_next(n,m,k,d) == e : Index.At(n)}) ->
    (&k2: Nat -> (Order.LE(1n+k2,k) & {iterate_next(n,m,k2,d) == e : Index.At(n)})):
  shorten_cycle_use(n,m,d,e,k,a,b,hlt_ab,hloop,hk,nat_sub_of_le(b,k,le_trans(b,n,k,hle_bn,hle_nk)))

def order_strict_or_eq(+a: Nat, +b: Nat, hle: Order.LE(a,b), neq: {a == b : Nat} -> Empty) ->
    Order.LE(1n+a,b):
  match a:
    case 0n:
      match b:
        case 0n: Index.absurd(Empty,neq({==}))
        case 1n+pb: Unit{}
    case 1n+pa:
      match b:
        case 0n: Index.absurd(Order.LE(2n+pa,0n),hle)
        case 1n+pb:
          order_strict_or_eq(pa,pb,hle,heq => neq(Equal.cong(Nat,Nat,x => 1n+x,pa,pb,heq)))

def collision_ordered_cmp(+n: Nat, +m: Core<n>, +d: Index.At(n), +e: Index.At(n), +k: Nat,
    +i: Index.At(1n+n), +j: Index.At(1n+n),
    apart: {i == j : Index.At(1n+n)} -> Empty,
    hle_nk: Order.LE(n,k),
    hloop_ij: {iterate_next(n,m,Index.value(1n+n,i),d) == iterate_next(n,m,Index.value(1n+n,j),d) : Index.At(n)},
    hk: {iterate_next(n,m,k,d) == e : Index.At(n)},
    cmp_ij: Order.Order<Index.value(1n+n,i),Index.value(1n+n,j)>) ->
    (&k2: Nat -> (Order.LE(1n+k2,k) & {iterate_next(n,m,k2,d) == e : Index.At(n)})):
  match cmp_ij:
    case Order.Fits{hle_ij}:
      shorten_cycle(n,m,d,e,k,Index.value(1n+n,i),Index.value(1n+n,j),
        order_strict_or_eq(Index.value(1n+n,i),Index.value(1n+n,j),hle_ij,
          heq => apart(Finite.index_value_injective(1n+n,i,j,heq))),
        index_value_le_pred(n,j),hle_nk,hloop_ij,hk)
    case Order.Over{hlt_ji}:
      shorten_cycle(n,m,d,e,k,Index.value(1n+n,j),Index.value(1n+n,i),hlt_ji,index_value_le_pred(n,i),hle_nk,
        Equal.sym(Index.At(n),iterate_next(n,m,Index.value(1n+n,i),d),iterate_next(n,m,Index.value(1n+n,j),d),hloop_ij),hk)

def collision_ordered(+n: Nat, +m: Core<n>, +d: Index.At(n), +e: Index.At(n), +k: Nat,
    hle_nk: Order.LE(n,k), hk: {iterate_next(n,m,k,d) == e : Index.At(n)},
    col: Finite.Collision<1n+n,n,iterates_vec(n,m,1n+n,d)>) ->
    (&k2: Nat -> (Order.LE(1n+k2,k) & {iterate_next(n,m,k2,d) == e : Index.At(n)})):
  match col:
    case Finite.Collision{i,j,same,apart}:
      +i: Index.At(1n+n) = i
      +j: Index.At(1n+n) = j
      +vi: Nat = Index.value(1n+n,i)
      +vj: Nat = Index.value(1n+n,j)
      +hi_it: {Finite.get(Index.At(n),1n+n,iterates_vec(n,m,1n+n,d),i) == iterate_next(n,m,vi,d) : Index.At(n)} =
        get_iterates_vec(n,m,1n+n,d,i)
      +hj_it: {Finite.get(Index.At(n),1n+n,iterates_vec(n,m,1n+n,d),j) == iterate_next(n,m,vj,d) : Index.At(n)} =
        get_iterates_vec(n,m,1n+n,d,j)
      +hloop_ij: {iterate_next(n,m,vi,d) == iterate_next(n,m,vj,d) : Index.At(n)} =
        Equal.trans(Index.At(n),iterate_next(n,m,vi,d),
          Finite.get(Index.At(n),1n+n,iterates_vec(n,m,1n+n,d),i),
          iterate_next(n,m,vj,d),
          Equal.sym(Index.At(n),Finite.get(Index.At(n),1n+n,iterates_vec(n,m,1n+n,d),i),iterate_next(n,m,vi,d),hi_it),
          Equal.trans(Index.At(n),
            Finite.get(Index.At(n),1n+n,iterates_vec(n,m,1n+n,d),i),
            Finite.get(Index.At(n),1n+n,iterates_vec(n,m,1n+n,d),j),
            iterate_next(n,m,vj,d),same,hj_it))
      collision_ordered_cmp(n,m,d,e,k,i,j,apart,hle_nk,hloop_ij,hk,Order.compare(vi,vj))

def iterate_bounded_lt_use(+n: Nat, +m: Core<n>, +d: Index.At(n), +e: Index.At(n), +k: Nat,
    hk: {iterate_next(n,m,k,d) == e : Index.At(n)},
    sub_lt: &idx: Index.At(n) -> {Index.value(n,idx) == k : Nat}) ->
    (&idx: Index.At(n) -> {iterate_next(n,m,Index.value(n,idx),d) == e : Index.At(n)}):
  match sub_lt:
    case (idx,hval):
      +idx: Index.At(n) = idx
      (idx,
       Equal.trans(Index.At(n),iterate_next(n,m,Index.value(n,idx),d),iterate_next(n,m,k,d),e,
         Equal.cong(Nat,Index.At(n),s => iterate_next(n,m,s,d),Index.value(n,idx),k,hval),hk))

def iterate_bounded_short_use(+pf: Nat, +n: Nat, +m: Core<n>, +d: Index.At(n), +e: Index.At(n), +k: Nat,
    hfuel: Order.LE(k,1n+pf),
    short: &k2: Nat -> (Order.LE(1n+k2,k) & {iterate_next(n,m,k2,d) == e : Index.At(n)}),
    rec: @+k2: Nat -> Order.LE(k2,pf) -> {iterate_next(n,m,k2,d) == e : Index.At(n)} ->
      (&idx: Index.At(n) -> {iterate_next(n,m,Index.value(n,idx),d) == e : Index.At(n)})) ->
    (&idx: Index.At(n) -> {iterate_next(n,m,Index.value(n,idx),d) == e : Index.At(n)}):
  match short:
    case (k2,(hlt_k2,hk2)):
      +k2: Nat = k2
      rec(k2,le_trans(1n+k2,k,1n+pf,hlt_k2,hfuel),hk2)

def iterate_bounded_zero(+k: Nat, +n: Nat, +m: Core<n>, +d: Index.At(n), +e: Index.At(n),
    hfuel: Order.LE(k,0n), hk: {iterate_next(n,m,k,d) == e : Index.At(n)}) ->
    (&idx: Index.At(n) -> {iterate_next(n,m,Index.value(n,idx),d) == e : Index.At(n)}):
  match k:
    case 0n:
      match n:
        case 0n: Index.absurd(&idx: Index.At(0n) -> {iterate_next(0n,m,Index.value(0n,idx),d) == e : Index.At(0n)},d)
        case 1n+pn: (Index.ZeroIndex{},hk)
    case 1n+pk:
      Index.absurd(&idx: Index.At(n) -> {iterate_next(n,m,Index.value(n,idx),d) == e : Index.At(n)},hfuel)

def iterate_bounded_succ_cmp(+pf: Nat, +n: Nat, +m: Core<n>, +d: Index.At(n), +e: Index.At(n),
    +k: Nat, hfuel: Order.LE(k,1n+pf), hk: {iterate_next(n,m,k,d) == e : Index.At(n)},
    cmp_kn: Order.Order<1n+k,n>,
    rec: @+k2: Nat -> Order.LE(k2,pf) -> {iterate_next(n,m,k2,d) == e : Index.At(n)} ->
      (&idx: Index.At(n) -> {iterate_next(n,m,Index.value(n,idx),d) == e : Index.At(n)})) ->
    (&idx: Index.At(n) -> {iterate_next(n,m,Index.value(n,idx),d) == e : Index.At(n)}):
  match cmp_kn:
    case Order.Fits{hlt_kn}:
      iterate_bounded_lt_use(n,m,d,e,k,hk,index_of_lt(k,n,hlt_kn))
    case Order.Over{hle_nk}:
      iterate_bounded_short_use(pf,n,m,d,e,k,hfuel,
        collision_ordered(n,m,d,e,k,hle_nk,hk,Finite.collision(n,iterates_vec(n,m,1n+n,d))),
        rec)

def iterate_bounded_fuel(+fuel: Nat, +n: Nat, +m: Core<n>, +d: Index.At(n), +e: Index.At(n),
    +k: Nat, hfuel: Order.LE(k,fuel), hk: {iterate_next(n,m,k,d) == e : Index.At(n)}) ->
    (&idx: Index.At(n) -> {iterate_next(n,m,Index.value(n,idx),d) == e : Index.At(n)}):
  match fuel:
    case 0n:
      iterate_bounded_zero(k,n,m,d,e,hfuel,hk)
    case 1n+pf:
      iterate_bounded_succ_cmp(pf,n,m,d,e,k,hfuel,hk,Order.compare(1n+k,n),
        k2 => hf2 => hk2 => iterate_bounded_fuel(pf,n,m,d,e,k2,hf2,hk2))

# [proof->req~clafer-structural-satisfaction~1]
def iterate_bounded(+n: Nat, +m: Core<n>, +d: Index.At(n), +e: Index.At(n),
    +k: Nat, hk: {iterate_next(n,m,k,d) == e : Index.At(n)}) ->
    (&idx: Index.At(n) -> {iterate_next(n,m,Index.value(n,idx),d) == e : Index.At(n)}):
  iterate_bounded_fuel(k,n,m,d,e,k,Order.refl(k),hk)

def ancestor_to_bounded_use(+n: Nat, +m: Core<n>, +d: Index.At(n), +e: Index.At(n),
    it: &k: Nat -> {iterate_next(n,m,k,d) == e : Index.At(n)}) ->
    (&idx: Index.At(n) -> {iterate_next(n,m,Index.value(n,idx),d) == e : Index.At(n)}):
  match it:
    case (k,hk): iterate_bounded(n,m,d,e,k,hk)

# [proof->req~clafer-structural-satisfaction~1]
def ancestor_to_bounded(+n: Nat, +m: Core<n>, +d: Index.At(n), +e: Index.At(n),
    +anc: Ancestor<n,m,d,e>) ->
    (&idx: Index.At(n) -> {iterate_next(n,m,Index.value(n,idx),d) == e : Index.At(n)}):
  ancestor_to_bounded_use(n,m,d,e,ancestor_to_iterate(n,m,d,e,anc))

# [proof->req~clafer-structural-satisfaction~1]
def bounded_to_ancestor(+n: Nat, +m: Core<n>, +d: Index.At(n), +e: Index.At(n),
    +idx: Index.At(n), hk: {iterate_next(n,m,Index.value(n,idx),d) == e : Index.At(n)}) ->
    Ancestor<n,m,d,e>:
  iterate_to_ancestor(n,m,d,e,Index.value(n,idx),hk)

# Executable sound & complete decidability of Ancestor and SuperPlus (TransGen).
def anc_flags_from(+len: Nat, +n: Nat, +m: Core<n>, +d: Index.At(n), +e: Index.At(n),
    +ks: Finite.Vec(Index.At(n),len)) -> Finite.Vec(Bool,len):
  match len:
    case 0n: Unit{}
    case 1n+p:
      match ks:
        case Finite.Cell{idx,rest}:
          Finite.Cell{idx_eq(n,iterate_next(n,m,Index.value(n,idx),d),e),anc_flags_from(p,n,m,d,e,rest)}

def get_anc_flags_from(+len: Nat, +n: Nat, +m: Core<n>, +d: Index.At(n), +e: Index.At(n),
    +ks: Finite.Vec(Index.At(n),len), +i: Index.At(len)) ->
    {Finite.get(Bool,len,anc_flags_from(len,n,m,d,e,ks),i) ==
      idx_eq(n,iterate_next(n,m,Index.value(n,Finite.get(Index.At(n),len,ks,i)),d),e) : Bool}:
  match len:
    case 0n:
      Index.absurd({Finite.get(Bool,0n,anc_flags_from(0n,n,m,d,e,ks),i) ==
        idx_eq(n,iterate_next(n,m,Index.value(n,Finite.get(Index.At(n),0n,ks,i)),d),e) : Bool},i)
    case 1n+p:
      match ks:
        case Finite.Cell{idx,rest}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{j}: get_anc_flags_from(p,n,m,d,e,rest,j)

def decide_ancestor(+n: Nat, +m: Core<n>, +d: Index.At(n), +e: Index.At(n)) -> Bool:
  vec_any_true(n,anc_flags_from(n,n,m,d,e,indices_vec(n)))

def ancestor_decide_sound_use(+n: Nat, +m: Core<n>, +d: Index.At(n), +e: Index.At(n),
    wit: VecGood<n,anc_flags_from(n,n,m,d,e,indices_vec(n))>) -> Ancestor<n,m,d,e>:
  match wit:
    case VecGood{i,hi}:
      +i: Index.At(n) = i
      +k_idx: Index.At(n) = Finite.get(Index.At(n),n,indices_vec(n),i)
      +hflag: {idx_eq(n,iterate_next(n,m,Index.value(n,k_idx),d),e) == True{} : Bool} =
        Equal.trans(Bool,
          idx_eq(n,iterate_next(n,m,Index.value(n,k_idx),d),e),
          Finite.get(Bool,n,anc_flags_from(n,n,m,d,e,indices_vec(n)),i),
          True{},
          Equal.sym(Bool,Finite.get(Bool,n,anc_flags_from(n,n,m,d,e,indices_vec(n)),i),
            idx_eq(n,iterate_next(n,m,Index.value(n,k_idx),d),e),
            get_anc_flags_from(n,n,m,d,e,indices_vec(n),i)),
          hi)
      bounded_to_ancestor(n,m,d,e,k_idx,idx_eq_sound(n,iterate_next(n,m,Index.value(n,k_idx),d),e,hflag))

def ancestor_decide_sound(+n: Nat, +m: Core<n>, +d: Index.At(n), +e: Index.At(n),
    +hok: {decide_ancestor(n,m,d,e) == True{} : Bool}) -> Ancestor<n,m,d,e>:
  ancestor_decide_sound_use(n,m,d,e,vec_any_witness(n,anc_flags_from(n,n,m,d,e,indices_vec(n)),hok))

def ancestor_decide_complete_use(+n: Nat, +m: Core<n>, +d: Index.At(n), +e: Index.At(n),
    bnd: &idx: Index.At(n) -> {iterate_next(n,m,Index.value(n,idx),d) == e : Index.At(n)}) ->
    {decide_ancestor(n,m,d,e) == True{} : Bool}:
  match bnd:
    case (idx,hiter):
      +idx: Index.At(n) = idx
      +hget: {Finite.get(Index.At(n),n,indices_vec(n),idx) == idx : Index.At(n)} = get_indices_vec(n,idx)
      +heq_b: {idx_eq(n,iterate_next(n,m,Index.value(n,idx),d),e) == True{} : Bool} =
        idx_eq_complete(n,iterate_next(n,m,Index.value(n,idx),d),e,hiter)
      +hcell: {Finite.get(Bool,n,anc_flags_from(n,n,m,d,e,indices_vec(n)),idx) == True{} : Bool} =
        Equal.trans(Bool,
          Finite.get(Bool,n,anc_flags_from(n,n,m,d,e,indices_vec(n)),idx),
          idx_eq(n,iterate_next(n,m,Index.value(n,Finite.get(Index.At(n),n,indices_vec(n),idx)),d),e),
          True{},
          get_anc_flags_from(n,n,m,d,e,indices_vec(n),idx),
          Equal.trans(Bool,
            idx_eq(n,iterate_next(n,m,Index.value(n,Finite.get(Index.At(n),n,indices_vec(n),idx)),d),e),
            idx_eq(n,iterate_next(n,m,Index.value(n,idx),d),e),
            True{},
            Equal.cong(Index.At(n),Bool,k => idx_eq(n,iterate_next(n,m,Index.value(n,k),d),e),
              Finite.get(Index.At(n),n,indices_vec(n),idx),idx,hget),
            heq_b))
      vec_any_complete(n,anc_flags_from(n,n,m,d,e,indices_vec(n)),idx,hcell)

def ancestor_decide_complete(+n: Nat, +m: Core<n>, +d: Index.At(n), +e: Index.At(n),
    +anc: Ancestor<n,m,d,e>) -> {decide_ancestor(n,m,d,e) == True{} : Bool}:
  ancestor_decide_complete_use(n,m,d,e,ancestor_to_bounded(n,m,d,e,anc))

type SuperPlus<-n: Nat, -m: Core<n>, -c: Index.At(n), -d: Index.At(n)> is Data:
  SuperPlus{
    +mid: Index.At(n),
    +edge: {row_super(n,m,c) == Some{mid} : Maybe<&2,Index.At(n)>},
    +rest: Ancestor<n,m,mid,d>
  }

def super_plus_one(+n: Nat, +m: Core<n>, +c: Index.At(n), +d: Index.At(n),
    edge: {row_super(n,m,c) == Some{d} : Maybe<&2,Index.At(n)>}) -> SuperPlus<n,m,c,d>:
  SuperPlus{d,edge,ancestor_refl(n,m,d)}

def super_plus_to_ancestor(+n: Nat, +m: Core<n>, +c: Index.At(n), +d: Index.At(n),
    sp: SuperPlus<n,m,c,d>) -> Ancestor<n,m,c,d>:
  match sp:
    case SuperPlus{mid,edge,rest}: ancestor_step(n,m,c,mid,d,edge,rest)

def super_plus_step(+n: Nat, +m: Core<n>, +c: Index.At(n), +mid: Index.At(n), +d: Index.At(n),
    edge: {row_super(n,m,c) == Some{mid} : Maybe<&2,Index.At(n)>},
    rest: SuperPlus<n,m,mid,d>) -> SuperPlus<n,m,c,d>:
  SuperPlus{mid,edge,super_plus_to_ancestor(n,m,mid,d,rest)}

def super_plus_of_step_anc(-n: Nat, -m: Core<n>, -c: Index.At(n), +s: Index.At(n), -d: Index.At(n),
    edge: {row_super(n,m,c) == Some{s} : Maybe<&2,Index.At(n)>},
    anc: Ancestor<n,m,s,d>) -> SuperPlus<n,m,c,d>:
  SuperPlus{s,edge,anc}

def decide_super_plus_opt(+n: Nat, +m: Core<n>, sup: Maybe<&2,Index.At(n)>, +d: Index.At(n)) -> Bool:
  match sup:
    case None{}: False{}
    case Some{s}: decide_ancestor(n,m,s,d)

def decide_super_plus(+n: Nat, +m: Core<n>, +c: Index.At(n), +d: Index.At(n)) -> Bool:
  decide_super_plus_opt(n,m,row_super(n,m,c),d)

def super_plus_sound_step(+n: Nat, +m: Core<n>, +c: Index.At(n), +d: Index.At(n),
    +sup: Maybe<&2,Index.At(n)>, hsup: {row_super(n,m,c) == sup : Maybe<&2,Index.At(n)>},
    hok: {decide_super_plus_opt(n,m,sup,d) == True{} : Bool}) -> SuperPlus<n,m,c,d>:
  match sup:
    case None{}: Index.absurd(SuperPlus<n,m,c,d>,Logic.false_true(hok))
    case Some{s}: SuperPlus{s,hsup,ancestor_decide_sound(n,m,s,d,hok)}

def super_plus_decide_sound(+n: Nat, +m: Core<n>, +c: Index.At(n), +d: Index.At(n),
    hok: {decide_super_plus(n,m,c,d) == True{} : Bool}) -> SuperPlus<n,m,c,d>:
  super_plus_sound_step(n,m,c,d,row_super(n,m,c),{==},hok)

def super_plus_decide_complete(+n: Nat, +m: Core<n>, +c: Index.At(n), +d: Index.At(n),
    sp: SuperPlus<n,m,c,d>) -> {decide_super_plus(n,m,c,d) == True{} : Bool}:
  match sp:
    case SuperPlus{mid,edge,rest}:
      Equal.trans(Bool,decide_super_plus(n,m,c,d),decide_ancestor(n,m,mid,d),True{},
        Equal.cong(Maybe<&2,Index.At(n)>,Bool,o => decide_super_plus_opt(n,m,o,d),row_super(n,m,c),Some{mid},edge),
        ancestor_decide_complete(n,m,mid,d,rest))

# EffectiveCore.WellFormed as pure copyable Data with sound & complete FamWF equivalence.
def wf_root_origin_at(+n: Nat, +m: Core<n>, +c: Index.At(n)) -> Bool:
  Lookup.bool_eq(DecideWF.is_synth_root(row_origin(n,m,c)),idx_eq(n,c,core_root(n,m)))

def wf_root_origin_vec(+k: Nat, +n: Nat, +m: Core<n>, +cs: Finite.Vec(Index.At(n),k)) -> Finite.Vec(Bool,k):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match cs:
        case Finite.Cell{c,rest}: Finite.Cell{wf_root_origin_at(n,m,c),wf_root_origin_vec(p,n,m,rest)}

def get_wf_root_origin_vec(+k: Nat, +n: Nat, +m: Core<n>, +cs: Finite.Vec(Index.At(n),k), +i: Index.At(k)) ->
    {Finite.get(Bool,k,wf_root_origin_vec(k,n,m,cs),i) == wf_root_origin_at(n,m,Finite.get(Index.At(n),k,cs,i)) : Bool}:
  match k:
    case 0n: Index.absurd({Finite.get(Bool,0n,wf_root_origin_vec(0n,n,m,cs),i) == wf_root_origin_at(n,m,Finite.get(Index.At(n),0n,cs,i)) : Bool},i)
    case 1n+p:
      match cs:
        case Finite.Cell{c,rest}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{j}: get_wf_root_origin_vec(p,n,m,rest,j)

def wf_root_shape_bool(+n: Nat, +m: Core<n>) -> Bool:
  +r: Index.At(n) = core_root(n,m)
  Bool.and(is_none_idx(n,row_parent(n,m,r)),
    Bool.and(ref_is_basic(n,row_ref(n,m,r)),
      Bool.and(is_none_idx(n,row_super(n,m,r)),Bool.not(row_abstract(n,m,r)))))

def wf_prim_body_bool(+n: Nat, +m: Core<n>, +c: Index.At(n)) -> Bool:
  Bool.and(opt_idx_eq(n,row_parent(n,m,c),Some{core_root(n,m)}),
    Bool.and(ref_is_basic(n,row_ref(n,m,c)),is_none_idx(n,row_super(n,m,c))))

def wf_prim_origin_check(+n: Nat, +m: Core<n>, +c: Index.At(n), orig: Syntax.Origin) -> Bool:
  match orig:
    case Syntax.SyntheticRoot{}: True{}
    case Syntax.User{}: True{}
    case Syntax.Primitive{dom}: wf_prim_body_bool(n,m,c)

def wf_prim_shape_at(+n: Nat, +m: Core<n>, +c: Index.At(n)) -> Bool:
  wf_prim_origin_check(n,m,c,row_origin(n,m,c))

def wf_prim_shape_vec(+k: Nat, +n: Nat, +m: Core<n>, +cs: Finite.Vec(Index.At(n),k)) -> Finite.Vec(Bool,k):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match cs:
        case Finite.Cell{c,rest}: Finite.Cell{wf_prim_shape_at(n,m,c),wf_prim_shape_vec(p,n,m,rest)}

def get_wf_prim_shape_vec(+k: Nat, +n: Nat, +m: Core<n>, +cs: Finite.Vec(Index.At(n),k), +i: Index.At(k)) ->
    {Finite.get(Bool,k,wf_prim_shape_vec(k,n,m,cs),i) == wf_prim_shape_at(n,m,Finite.get(Index.At(n),k,cs,i)) : Bool}:
  match k:
    case 0n: Index.absurd({Finite.get(Bool,0n,wf_prim_shape_vec(0n,n,m,cs),i) == wf_prim_shape_at(n,m,Finite.get(Index.At(n),0n,cs,i)) : Bool},i)
    case 1n+p:
      match cs:
        case Finite.Cell{c,rest}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{j}: get_wf_prim_shape_vec(p,n,m,rest,j)

def wf_parentless_abs_at(+n: Nat, +m: Core<n>, +c: Index.At(n)) -> Bool:
  DecideWF.imp_bool(Bool.and(is_none_idx(n,row_parent(n,m,c)),Bool.not(idx_eq(n,c,core_root(n,m)))),
    row_abstract(n,m,c))

def wf_parentless_abs_vec(+k: Nat, +n: Nat, +m: Core<n>, +cs: Finite.Vec(Index.At(n),k)) -> Finite.Vec(Bool,k):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match cs:
        case Finite.Cell{c,rest}: Finite.Cell{wf_parentless_abs_at(n,m,c),wf_parentless_abs_vec(p,n,m,rest)}

def get_wf_parentless_abs_vec(+k: Nat, +n: Nat, +m: Core<n>, +cs: Finite.Vec(Index.At(n),k), +i: Index.At(k)) ->
    {Finite.get(Bool,k,wf_parentless_abs_vec(k,n,m,cs),i) == wf_parentless_abs_at(n,m,Finite.get(Index.At(n),k,cs,i)) : Bool}:
  match k:
    case 0n: Index.absurd({Finite.get(Bool,0n,wf_parentless_abs_vec(0n,n,m,cs),i) == wf_parentless_abs_at(n,m,Finite.get(Index.At(n),0n,cs,i)) : Bool},i)
    case 1n+p:
      match cs:
        case Finite.Cell{c,rest}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{j}: get_wf_parentless_abs_vec(p,n,m,rest,j)

def wf_mult_bounds_at(+n: Nat, +m: Core<n>, +c: Index.At(n)) -> Bool:
  DecideWF.valid_range_bool(row_mult(n,m,c))

def wf_mult_bounds_vec(+k: Nat, +n: Nat, +m: Core<n>, +cs: Finite.Vec(Index.At(n),k)) -> Finite.Vec(Bool,k):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match cs:
        case Finite.Cell{c,rest}: Finite.Cell{wf_mult_bounds_at(n,m,c),wf_mult_bounds_vec(p,n,m,rest)}

def get_wf_mult_bounds_vec(+k: Nat, +n: Nat, +m: Core<n>, +cs: Finite.Vec(Index.At(n),k), +i: Index.At(k)) ->
    {Finite.get(Bool,k,wf_mult_bounds_vec(k,n,m,cs),i) == wf_mult_bounds_at(n,m,Finite.get(Index.At(n),k,cs,i)) : Bool}:
  match k:
    case 0n: Index.absurd({Finite.get(Bool,0n,wf_mult_bounds_vec(0n,n,m,cs),i) == wf_mult_bounds_at(n,m,Finite.get(Index.At(n),0n,cs,i)) : Bool},i)
    case 1n+p:
      match cs:
        case Finite.Cell{c,rest}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{j}: get_wf_mult_bounds_vec(p,n,m,rest,j)

def wf_group_bounds_at(+n: Nat, +m: Core<n>, +c: Index.At(n)) -> Bool:
  DecideWF.valid_range_bool(group_at(n,m,c))

def wf_group_bounds_vec(+k: Nat, +n: Nat, +m: Core<n>, +cs: Finite.Vec(Index.At(n),k)) -> Finite.Vec(Bool,k):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match cs:
        case Finite.Cell{c,rest}: Finite.Cell{wf_group_bounds_at(n,m,c),wf_group_bounds_vec(p,n,m,rest)}

def get_wf_group_bounds_vec(+k: Nat, +n: Nat, +m: Core<n>, +cs: Finite.Vec(Index.At(n),k), +i: Index.At(k)) ->
    {Finite.get(Bool,k,wf_group_bounds_vec(k,n,m,cs),i) == wf_group_bounds_at(n,m,Finite.get(Index.At(n),k,cs,i)) : Bool}:
  match k:
    case 0n: Index.absurd({Finite.get(Bool,0n,wf_group_bounds_vec(0n,n,m,cs),i) == wf_group_bounds_at(n,m,Finite.get(Index.At(n),0n,cs,i)) : Bool},i)
    case 1n+p:
      match cs:
        case Finite.Cell{c,rest}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{j}: get_wf_group_bounds_vec(p,n,m,rest,j)

# Pairwise WF checks (tag 0..6 selects the single clause so each affine hypothesis is certified alone).
def wf_pair_clause(+tag: Nat, +n: Nat, +m: Core<n>,
    +pr: Finite.Vec(Nat,n), +sr: Finite.Vec(Nat,n), +c: Index.At(n), +o: Index.At(n)) -> Bool:
  match tag:
    case 0n:
      DecideWF.imp_bool(DecideWF.same_prim_origin(row_origin(n,m,c),row_origin(n,m,o)),idx_eq(n,c,o))
    case 1n:
      DecideWF.imp_bool(Bool.and(opt_idx_eq(n,row_parent(n,m,c),Some{o}),row_abstract(n,m,c)),row_abstract(n,m,o))
    case 2n:
      DecideWF.imp_bool(opt_idx_eq(n,row_super(n,m,c),Some{o}),
        Kinds.check(FamilyRef.kind(Index.At(n),row_ref(n,m,c)),FamilyRef.kind(Index.At(n),row_ref(n,m,o))))
    case 3n:
      DecideWF.imp_bool(Bool.and(opt_idx_eq(n,row_super(n,m,c),Some{o}),Bool.not(is_none_idx(n,row_parent(n,m,o)))),
        opt_idx_eq(n,row_parent(n,m,c),row_parent(n,m,o)))
    case 4n:
      DecideWF.imp_bool(opt_idx_eq(n,row_parent(n,m,c),Some{o}),
        DecideWF.is_le_nat(1n+Finite.get(Nat,n,pr,o),Finite.get(Nat,n,pr,c)))
    case 5n:
      DecideWF.imp_bool(opt_idx_eq(n,row_super(n,m,c),Some{o}),
        DecideWF.is_le_nat(1n+Finite.get(Nat,n,sr,o),Finite.get(Nat,n,sr,c)))
    case 6n+rest:
      DecideWF.imp_bool(Lookup.id_eq(id_at(n,m,c),id_at(n,m,o)),idx_eq(n,c,o))

def wf_pair_inner_vec(+tag: Nat, +k: Nat, +n: Nat, +m: Core<n>,
    +pr: Finite.Vec(Nat,n), +sr: Finite.Vec(Nat,n), +c: Index.At(n), +os: Finite.Vec(Index.At(n),k)) ->
    Finite.Vec(Bool,k):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match os:
        case Finite.Cell{o,rest}:
          Finite.Cell{wf_pair_clause(tag,n,m,pr,sr,c,o),wf_pair_inner_vec(tag,p,n,m,pr,sr,c,rest)}

def get_wf_pair_inner_vec(+tag: Nat, +k: Nat, +n: Nat, +m: Core<n>,
    +pr: Finite.Vec(Nat,n), +sr: Finite.Vec(Nat,n), +c: Index.At(n),
    +os: Finite.Vec(Index.At(n),k), +j: Index.At(k)) ->
    {Finite.get(Bool,k,wf_pair_inner_vec(tag,k,n,m,pr,sr,c,os),j) ==
      wf_pair_clause(tag,n,m,pr,sr,c,Finite.get(Index.At(n),k,os,j)) : Bool}:
  match k:
    case 0n:
      Index.absurd({Finite.get(Bool,0n,wf_pair_inner_vec(tag,0n,n,m,pr,sr,c,os),j) ==
        wf_pair_clause(tag,n,m,pr,sr,c,Finite.get(Index.At(n),0n,os,j)) : Bool},j)
    case 1n+p:
      match os:
        case Finite.Cell{o,rest}:
          match j:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{j2}: get_wf_pair_inner_vec(tag,p,n,m,pr,sr,c,rest,j2)

def wf_pair_outer_vec(+tag: Nat, +k: Nat, +n: Nat, +m: Core<n>,
    +pr: Finite.Vec(Nat,n), +sr: Finite.Vec(Nat,n), +cs: Finite.Vec(Index.At(n),k)) ->
    Finite.Vec(Bool,k):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match cs:
        case Finite.Cell{c,rest}:
          Finite.Cell{vec_all_true(n,wf_pair_inner_vec(tag,n,n,m,pr,sr,c,indices_vec(n))),
            wf_pair_outer_vec(tag,p,n,m,pr,sr,rest)}

def get_wf_pair_outer_vec(+tag: Nat, +k: Nat, +n: Nat, +m: Core<n>,
    +pr: Finite.Vec(Nat,n), +sr: Finite.Vec(Nat,n),
    +cs: Finite.Vec(Index.At(n),k), +i: Index.At(k)) ->
    {Finite.get(Bool,k,wf_pair_outer_vec(tag,k,n,m,pr,sr,cs),i) ==
      vec_all_true(n,wf_pair_inner_vec(tag,n,n,m,pr,sr,Finite.get(Index.At(n),k,cs,i),indices_vec(n))) : Bool}:
  match k:
    case 0n:
      Index.absurd({Finite.get(Bool,0n,wf_pair_outer_vec(tag,0n,n,m,pr,sr,cs),i) ==
        vec_all_true(n,wf_pair_inner_vec(tag,n,n,m,pr,sr,Finite.get(Index.At(n),0n,cs,i),indices_vec(n))) : Bool},i)
    case 1n+p:
      match cs:
        case Finite.Cell{c,rest}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{i2}: get_wf_pair_outer_vec(tag,p,n,m,pr,sr,rest,i2)

def wf_pair_grid_bool(+tag: Nat, +n: Nat, +m: Core<n>, +pr: Finite.Vec(Nat,n), +sr: Finite.Vec(Nat,n)) -> Bool:
  vec_all_true(n,wf_pair_outer_vec(tag,n,n,m,pr,sr,indices_vec(n)))

def wf_pair_grid_at(+tag: Nat, +n: Nat, +m: Core<n>, +pr: Finite.Vec(Nat,n), +sr: Finite.Vec(Nat,n),
    +hok: {wf_pair_grid_bool(tag,n,m,pr,sr) == True{} : Bool},
    +c: Index.At(n), +o: Index.At(n)) ->
    {wf_pair_clause(tag,n,m,pr,sr,c,o) == True{} : Bool}:
  +hrow_i: {Finite.get(Bool,n,wf_pair_outer_vec(tag,n,n,m,pr,sr,indices_vec(n)),c) == True{} : Bool} =
    vec_all_at(n,wf_pair_outer_vec(tag,n,n,m,pr,sr,indices_vec(n)),hok,c)
  +hrow_get: {vec_all_true(n,wf_pair_inner_vec(tag,n,n,m,pr,sr,Finite.get(Index.At(n),n,indices_vec(n),c),indices_vec(n))) == True{} : Bool} =
    Equal.trans(Bool,
      vec_all_true(n,wf_pair_inner_vec(tag,n,n,m,pr,sr,Finite.get(Index.At(n),n,indices_vec(n),c),indices_vec(n))),
      Finite.get(Bool,n,wf_pair_outer_vec(tag,n,n,m,pr,sr,indices_vec(n)),c),
      True{},
      Equal.sym(Bool,Finite.get(Bool,n,wf_pair_outer_vec(tag,n,n,m,pr,sr,indices_vec(n)),c),
        vec_all_true(n,wf_pair_inner_vec(tag,n,n,m,pr,sr,Finite.get(Index.At(n),n,indices_vec(n),c),indices_vec(n))),
        get_wf_pair_outer_vec(tag,n,n,m,pr,sr,indices_vec(n),c)),
      hrow_i)
  +hrow_c: {vec_all_true(n,wf_pair_inner_vec(tag,n,n,m,pr,sr,c,indices_vec(n))) == True{} : Bool} =
    Equal.trans(Bool,
      vec_all_true(n,wf_pair_inner_vec(tag,n,n,m,pr,sr,c,indices_vec(n))),
      vec_all_true(n,wf_pair_inner_vec(tag,n,n,m,pr,sr,Finite.get(Index.At(n),n,indices_vec(n),c),indices_vec(n))),
      True{},
      Equal.cong(Index.At(n),Bool,x => vec_all_true(n,wf_pair_inner_vec(tag,n,n,m,pr,sr,x,indices_vec(n))),
        c,Finite.get(Index.At(n),n,indices_vec(n),c),
        Equal.sym(Index.At(n),Finite.get(Index.At(n),n,indices_vec(n),c),c,get_indices_vec(n,c))),
      hrow_get)
  +hcell_j: {Finite.get(Bool,n,wf_pair_inner_vec(tag,n,n,m,pr,sr,c,indices_vec(n)),o) == True{} : Bool} =
    vec_all_at(n,wf_pair_inner_vec(tag,n,n,m,pr,sr,c,indices_vec(n)),hrow_c,o)
  +hcell_get: {wf_pair_clause(tag,n,m,pr,sr,c,Finite.get(Index.At(n),n,indices_vec(n),o)) == True{} : Bool} =
    Equal.trans(Bool,
      wf_pair_clause(tag,n,m,pr,sr,c,Finite.get(Index.At(n),n,indices_vec(n),o)),
      Finite.get(Bool,n,wf_pair_inner_vec(tag,n,n,m,pr,sr,c,indices_vec(n)),o),
      True{},
      Equal.sym(Bool,Finite.get(Bool,n,wf_pair_inner_vec(tag,n,n,m,pr,sr,c,indices_vec(n)),o),
        wf_pair_clause(tag,n,m,pr,sr,c,Finite.get(Index.At(n),n,indices_vec(n),o)),
        get_wf_pair_inner_vec(tag,n,n,m,pr,sr,c,indices_vec(n),o)),
      hcell_j)
  Equal.trans(Bool,
    wf_pair_clause(tag,n,m,pr,sr,c,o),
    wf_pair_clause(tag,n,m,pr,sr,c,Finite.get(Index.At(n),n,indices_vec(n),o)),
    True{},
    Equal.cong(Index.At(n),Bool,y => wf_pair_clause(tag,n,m,pr,sr,c,y),
      o,Finite.get(Index.At(n),n,indices_vec(n),o),
      Equal.sym(Index.At(n),Finite.get(Index.At(n),n,indices_vec(n),o),o,get_indices_vec(n,o))),
    hcell_get)

def certify_pair_inner_use(+tag: Nat, +n: Nat, +m: Core<n>,
    +pr: Finite.Vec(Nat,n), +sr: Finite.Vec(Nat,n), +c: Index.At(n),
    dec_in: Either<&2,&2,{vec_all_true(n,wf_pair_inner_vec(tag,n,n,m,pr,sr,c,indices_vec(n))) == True{} : Bool},
      VecBad<n,wf_pair_inner_vec(tag,n,n,m,pr,sr,c,indices_vec(n))>>,
    hrow_bad: {vec_all_true(n,wf_pair_inner_vec(tag,n,n,m,pr,sr,c,indices_vec(n))) == False{} : Bool},
    refute_pair: @+o: Index.At(n) -> {wf_pair_clause(tag,n,m,pr,sr,c,o) == False{} : Bool} -> Empty) -> Empty:
  match dec_in:
    case Inl{hok_in}:
      Logic.false_true(Equal.trans(Bool,False{},
        vec_all_true(n,wf_pair_inner_vec(tag,n,n,m,pr,sr,c,indices_vec(n))),True{},
        Equal.sym(Bool,vec_all_true(n,wf_pair_inner_vec(tag,n,n,m,pr,sr,c,indices_vec(n))),False{},hrow_bad),
        hok_in))
    case Inr{VecBad{j,hj_bad}}:
      +j: Index.At(n) = j
      +o: Index.At(n) = Finite.get(Index.At(n),n,indices_vec(n),j)
      +hclause_bad: {wf_pair_clause(tag,n,m,pr,sr,c,o) == False{} : Bool} =
        Equal.trans(Bool,wf_pair_clause(tag,n,m,pr,sr,c,o),
          Finite.get(Bool,n,wf_pair_inner_vec(tag,n,n,m,pr,sr,c,indices_vec(n)),j),
          False{},
          Equal.sym(Bool,Finite.get(Bool,n,wf_pair_inner_vec(tag,n,n,m,pr,sr,c,indices_vec(n)),j),
            wf_pair_clause(tag,n,m,pr,sr,c,o),
            get_wf_pair_inner_vec(tag,n,n,m,pr,sr,c,indices_vec(n),j)),
          hj_bad)
      refute_pair(o,hclause_bad)

def certify_pair_grid(+tag: Nat, +n: Nat, +m: Core<n>,
    +pr: Finite.Vec(Nat,n), +sr: Finite.Vec(Nat,n),
    refute: @+c: Index.At(n) -> @+o: Index.At(n) ->
      {wf_pair_clause(tag,n,m,pr,sr,c,o) == False{} : Bool} -> Empty) ->
    {wf_pair_grid_bool(tag,n,m,pr,sr) == True{} : Bool}:
  vec_certify_all(n,wf_pair_outer_vec(tag,n,n,m,pr,sr,indices_vec(n)),
    i => hi_bad => (
      +c: Index.At(n) = Finite.get(Index.At(n),n,indices_vec(n),i)
      +hrow_bad: {vec_all_true(n,wf_pair_inner_vec(tag,n,n,m,pr,sr,c,indices_vec(n))) == False{} : Bool} =
        Equal.trans(Bool,
          vec_all_true(n,wf_pair_inner_vec(tag,n,n,m,pr,sr,c,indices_vec(n))),
          Finite.get(Bool,n,wf_pair_outer_vec(tag,n,n,m,pr,sr,indices_vec(n)),i),
          False{},
          Equal.sym(Bool,Finite.get(Bool,n,wf_pair_outer_vec(tag,n,n,m,pr,sr,indices_vec(n)),i),
            vec_all_true(n,wf_pair_inner_vec(tag,n,n,m,pr,sr,c,indices_vec(n))),
            get_wf_pair_outer_vec(tag,n,n,m,pr,sr,indices_vec(n),i)),
          hi_bad)
      certify_pair_inner_use(tag,n,m,pr,sr,c,
        vec_decide_all(n,wf_pair_inner_vec(tag,n,n,m,pr,sr,c,indices_vec(n))),
        hrow_bad,o => hbad => refute(c,o,hbad))
    ))

def check_core_wf(+n: Nat, +m: Core<n>, +pr: Finite.Vec(Nat,n), +sr: Finite.Vec(Nat,n)) -> Bool:
  +ivs: Finite.Vec(Index.At(n),n) = indices_vec(n)
  Bool.and(vec_all_true(n,wf_root_origin_vec(n,n,m,ivs)),
    Bool.and(wf_root_shape_bool(n,m),
      Bool.and(vec_all_true(n,wf_prim_shape_vec(n,n,m,ivs)),
        Bool.and(wf_pair_grid_bool(0n,n,m,pr,sr),
          Bool.and(vec_all_true(n,wf_parentless_abs_vec(n,n,m,ivs)),
            Bool.and(wf_pair_grid_bool(1n,n,m,pr,sr),
              Bool.and(wf_pair_grid_bool(2n,n,m,pr,sr),
                Bool.and(wf_pair_grid_bool(3n,n,m,pr,sr),
                  Bool.and(wf_pair_grid_bool(4n,n,m,pr,sr),
                    Bool.and(wf_pair_grid_bool(5n,n,m,pr,sr),
                      Bool.and(vec_all_true(n,wf_mult_bounds_vec(n,n,m,ivs)),
                        Bool.and(wf_pair_grid_bool(6n,n,m,pr,sr),
                          vec_all_true(n,wf_group_bounds_vec(n,n,m,ivs))))))))))))))

# [impl->req~clafer-effective-core~1]
type WellFormed<-n: Nat, -m: Core<n>> is Data:
  WellFormed{
    +parent_ranks: Finite.Vec(Nat,n),
    +super_ranks: Finite.Vec(Nat,n),
    +ok: {check_core_wf(n,m,parent_ranks,super_ranks) == True{} : Bool}
  }

def wf_parent_ranks(-n: Nat, -m: Core<n>, wf: WellFormed<n,m>) -> Finite.Vec(Nat,n):
  match wf:
    case WellFormed{pr,sr,ok}: pr

def wf_super_ranks(-n: Nat, -m: Core<n>, wf: WellFormed<n,m>) -> Finite.Vec(Nat,n):
  match wf:
    case WellFormed{pr,sr,ok}: sr

def wf_ok(-n: Nat, -m: Core<n>, +wf: WellFormed<n,m>) ->
    {check_core_wf(n,m,wf_parent_ranks(n,m,wf),wf_super_ranks(n,m,wf)) == True{} : Bool}:
  match wf:
    case WellFormed{pr,sr,ok}: ok

def ne_idx_not_bool(+n: Nat, +a: Index.At(n), +b: Index.At(n), +flag: Bool,
    hflag: {idx_eq(n,a,b) == flag : Bool}, neq: {a == b : Index.At(n)} -> Empty) ->
    {Bool.not(idx_eq(n,a,b)) == True{} : Bool}:
  match flag:
    case False{}: Equal.cong(Bool,Bool,Bool.not,idx_eq(n,a,b),False{},hflag)
    case True{}: Index.absurd({Bool.not(idx_eq(n,a,b)) == True{} : Bool},neq(idx_eq_sound(n,a,b,hflag)))

def ne_none_idx_not_bool(+n: Nat, +o: Maybe<&2,Index.At(n)>,
    neq: {o == None{} : Maybe<&2,Index.At(n)>} -> Empty) ->
    {Bool.not(is_none_idx(n,o)) == True{} : Bool}:
  match o:
    case None{}: Index.absurd({False{} == True{} : Bool},neq({==}))
    case Some{x}: {==}

def wf_parent_strict(+n: Nat, +m: Core<n>, +wf: WellFormed<n,m>,
    +c: Index.At(n), +p: Index.At(n),
    hp: {row_parent(n,m,c) == Some{p} : Maybe<&2,Index.At(n)>}) ->
    Order.LE(1n+Finite.get(Nat,n,wf_parent_ranks(n,m,wf),p),Finite.get(Nat,n,wf_parent_ranks(n,m,wf),c)):
  +pr: Finite.Vec(Nat,n) = wf_parent_ranks(n,m,wf)
  +sr: Finite.Vec(Nat,n) = wf_super_ranks(n,m,wf)
  +ivs: Finite.Vec(Index.At(n),n) = indices_vec(n)
  +b0: Bool = vec_all_true(n,wf_root_origin_vec(n,n,m,ivs))
  +b1: Bool = wf_root_shape_bool(n,m)
  +b2: Bool = vec_all_true(n,wf_prim_shape_vec(n,n,m,ivs))
  +b3: Bool = wf_pair_grid_bool(0n,n,m,pr,sr)
  +b4: Bool = vec_all_true(n,wf_parentless_abs_vec(n,n,m,ivs))
  +b5: Bool = wf_pair_grid_bool(1n,n,m,pr,sr)
  +b6: Bool = wf_pair_grid_bool(2n,n,m,pr,sr)
  +b7: Bool = wf_pair_grid_bool(3n,n,m,pr,sr)
  +b8: Bool = wf_pair_grid_bool(4n,n,m,pr,sr)
  +t9: Bool = Bool.and(wf_pair_grid_bool(5n,n,m,pr,sr),Bool.and(vec_all_true(n,wf_mult_bounds_vec(n,n,m,ivs)),Bool.and(wf_pair_grid_bool(6n,n,m,pr,sr),vec_all_true(n,wf_group_bounds_vec(n,n,m,ivs)))))
  +t8: Bool = Bool.and(b8,t9)
  +t7: Bool = Bool.and(b7,t8)
  +t6: Bool = Bool.and(b6,t7)
  +t5: Bool = Bool.and(b5,t6)
  +t4: Bool = Bool.and(b4,t5)
  +t3: Bool = Bool.and(b3,t4)
  +t2: Bool = Bool.and(b2,t3)
  +t1: Bool = Bool.and(b1,t2)
  +h1: {t1 == True{} : Bool} = Lookup.and_right(b0,t1,wf_ok(n,m,wf))
  +h2: {t2 == True{} : Bool} = Lookup.and_right(b1,t2,h1)
  +h3: {t3 == True{} : Bool} = Lookup.and_right(b2,t3,h2)
  +h4: {t4 == True{} : Bool} = Lookup.and_right(b3,t4,h3)
  +h5: {t5 == True{} : Bool} = Lookup.and_right(b4,t5,h4)
  +h6: {t6 == True{} : Bool} = Lookup.and_right(b5,t6,h5)
  +h7: {t7 == True{} : Bool} = Lookup.and_right(b6,t7,h6)
  +h8: {t8 == True{} : Bool} = Lookup.and_right(b7,t8,h7)
  +hb8: {b8 == True{} : Bool} = Lookup.and_left(b8,t9,h8)
  +himp: {wf_pair_clause(4n,n,m,pr,sr,c,p) == True{} : Bool} = wf_pair_grid_at(4n,n,m,pr,sr,hb8,c,p)
  DecideWF.le_of_bool(1n+Finite.get(Nat,n,pr,p),Finite.get(Nat,n,pr,c),
    DecideWF.imp_sound(opt_idx_eq(n,row_parent(n,m,c),Some{p}),
      DecideWF.is_le_nat(1n+Finite.get(Nat,n,pr,p),Finite.get(Nat,n,pr,c)),
      himp,opt_idx_eq_complete(n,row_parent(n,m,c),Some{p},hp)))

def wf_super_strict(+n: Nat, +m: Core<n>, +wf: WellFormed<n,m>,
    +c: Index.At(n), +s: Index.At(n),
    hs: {row_super(n,m,c) == Some{s} : Maybe<&2,Index.At(n)>}) ->
    Order.LE(1n+Finite.get(Nat,n,wf_super_ranks(n,m,wf),s),Finite.get(Nat,n,wf_super_ranks(n,m,wf),c)):
  +pr: Finite.Vec(Nat,n) = wf_parent_ranks(n,m,wf)
  +sr: Finite.Vec(Nat,n) = wf_super_ranks(n,m,wf)
  +ivs: Finite.Vec(Index.At(n),n) = indices_vec(n)
  +b0: Bool = vec_all_true(n,wf_root_origin_vec(n,n,m,ivs))
  +b1: Bool = wf_root_shape_bool(n,m)
  +b2: Bool = vec_all_true(n,wf_prim_shape_vec(n,n,m,ivs))
  +b3: Bool = wf_pair_grid_bool(0n,n,m,pr,sr)
  +b4: Bool = vec_all_true(n,wf_parentless_abs_vec(n,n,m,ivs))
  +b5: Bool = wf_pair_grid_bool(1n,n,m,pr,sr)
  +b6: Bool = wf_pair_grid_bool(2n,n,m,pr,sr)
  +b7: Bool = wf_pair_grid_bool(3n,n,m,pr,sr)
  +b8: Bool = wf_pair_grid_bool(4n,n,m,pr,sr)
  +b9: Bool = wf_pair_grid_bool(5n,n,m,pr,sr)
  +t10: Bool = Bool.and(vec_all_true(n,wf_mult_bounds_vec(n,n,m,ivs)),Bool.and(wf_pair_grid_bool(6n,n,m,pr,sr),vec_all_true(n,wf_group_bounds_vec(n,n,m,ivs))))
  +t9: Bool = Bool.and(b9,t10)
  +t8: Bool = Bool.and(b8,t9)
  +t7: Bool = Bool.and(b7,t8)
  +t6: Bool = Bool.and(b6,t7)
  +t5: Bool = Bool.and(b5,t6)
  +t4: Bool = Bool.and(b4,t5)
  +t3: Bool = Bool.and(b3,t4)
  +t2: Bool = Bool.and(b2,t3)
  +t1: Bool = Bool.and(b1,t2)
  +h9: {t9 == True{} : Bool} =
    Lookup.and_right(b8,t9,Lookup.and_right(b7,t8,Lookup.and_right(b6,t7,Lookup.and_right(b5,t6,
      Lookup.and_right(b4,t5,Lookup.and_right(b3,t4,Lookup.and_right(b2,t3,Lookup.and_right(b1,t2,
        Lookup.and_right(b0,t1,wf_ok(n,m,wf))))))))))
  +hb9: {b9 == True{} : Bool} = Lookup.and_left(b9,t10,h9)
  +himp: {wf_pair_clause(5n,n,m,pr,sr,c,s) == True{} : Bool} = wf_pair_grid_at(5n,n,m,pr,sr,hb9,c,s)
  DecideWF.le_of_bool(1n+Finite.get(Nat,n,sr,s),Finite.get(Nat,n,sr,c),
    DecideWF.imp_sound(opt_idx_eq(n,row_super(n,m,c),Some{s}),
      DecideWF.is_le_nat(1n+Finite.get(Nat,n,sr,s),Finite.get(Nat,n,sr,c)),
      himp,opt_idx_eq_complete(n,row_super(n,m,c),Some{s},hs)))

def wf_id_injective(+n: Nat, +m: Core<n>, +wf: WellFormed<n,m>,
    +c1: Index.At(n), +c2: Index.At(n),
    eq: {id_at(n,m,c1) == id_at(n,m,c2) : Context.DeclId}) ->
    {c1 == c2 : Index.At(n)}:
  +pr: Finite.Vec(Nat,n) = wf_parent_ranks(n,m,wf)
  +sr: Finite.Vec(Nat,n) = wf_super_ranks(n,m,wf)
  +ivs: Finite.Vec(Index.At(n),n) = indices_vec(n)
  +b0: Bool = vec_all_true(n,wf_root_origin_vec(n,n,m,ivs))
  +b1: Bool = wf_root_shape_bool(n,m)
  +b2: Bool = vec_all_true(n,wf_prim_shape_vec(n,n,m,ivs))
  +b3: Bool = wf_pair_grid_bool(0n,n,m,pr,sr)
  +b4: Bool = vec_all_true(n,wf_parentless_abs_vec(n,n,m,ivs))
  +b5: Bool = wf_pair_grid_bool(1n,n,m,pr,sr)
  +b6: Bool = wf_pair_grid_bool(2n,n,m,pr,sr)
  +b7: Bool = wf_pair_grid_bool(3n,n,m,pr,sr)
  +b8: Bool = wf_pair_grid_bool(4n,n,m,pr,sr)
  +b9: Bool = wf_pair_grid_bool(5n,n,m,pr,sr)
  +b10: Bool = vec_all_true(n,wf_mult_bounds_vec(n,n,m,ivs))
  +b11: Bool = wf_pair_grid_bool(6n,n,m,pr,sr)
  +b12: Bool = vec_all_true(n,wf_group_bounds_vec(n,n,m,ivs))
  +t11: Bool = Bool.and(b11,b12)
  +t10: Bool = Bool.and(b10,t11)
  +t9: Bool = Bool.and(b9,t10)
  +t8: Bool = Bool.and(b8,t9)
  +t7: Bool = Bool.and(b7,t8)
  +t6: Bool = Bool.and(b6,t7)
  +t5: Bool = Bool.and(b5,t6)
  +t4: Bool = Bool.and(b4,t5)
  +t3: Bool = Bool.and(b3,t4)
  +t2: Bool = Bool.and(b2,t3)
  +t1: Bool = Bool.and(b1,t2)
  +h11: {t11 == True{} : Bool} =
    Lookup.and_right(b10,t11,Lookup.and_right(b9,t10,Lookup.and_right(b8,t9,Lookup.and_right(b7,t8,
      Lookup.and_right(b6,t7,Lookup.and_right(b5,t6,Lookup.and_right(b4,t5,Lookup.and_right(b3,t4,
        Lookup.and_right(b2,t3,Lookup.and_right(b1,t2,Lookup.and_right(b0,t1,wf_ok(n,m,wf))))))))))))
  +hb11: {b11 == True{} : Bool} = Lookup.and_left(b11,b12,h11)
  +himp: {wf_pair_clause(6n,n,m,pr,sr,c1,c2) == True{} : Bool} = wf_pair_grid_at(6n,n,m,pr,sr,hb11,c1,c2)
  idx_eq_sound(n,c1,c2,
    DecideWF.imp_sound(Lookup.id_eq(id_at(n,m,c1),id_at(n,m,c2)),idx_eq(n,c1,c2),himp,
      Lookup.id_eq_complete(id_at(n,m,c1),id_at(n,m,c2),eq)))

def wf_group_valid(+n: Nat, +m: Core<n>, +wf: WellFormed<n,m>, +d: Index.At(n)) ->
    Defaults.ValidRange(group_at(n,m,d)):
  +pr: Finite.Vec(Nat,n) = wf_parent_ranks(n,m,wf)
  +sr: Finite.Vec(Nat,n) = wf_super_ranks(n,m,wf)
  +ivs: Finite.Vec(Index.At(n),n) = indices_vec(n)
  +b0: Bool = vec_all_true(n,wf_root_origin_vec(n,n,m,ivs))
  +b1: Bool = wf_root_shape_bool(n,m)
  +b2: Bool = vec_all_true(n,wf_prim_shape_vec(n,n,m,ivs))
  +b3: Bool = wf_pair_grid_bool(0n,n,m,pr,sr)
  +b4: Bool = vec_all_true(n,wf_parentless_abs_vec(n,n,m,ivs))
  +b5: Bool = wf_pair_grid_bool(1n,n,m,pr,sr)
  +b6: Bool = wf_pair_grid_bool(2n,n,m,pr,sr)
  +b7: Bool = wf_pair_grid_bool(3n,n,m,pr,sr)
  +b8: Bool = wf_pair_grid_bool(4n,n,m,pr,sr)
  +b9: Bool = wf_pair_grid_bool(5n,n,m,pr,sr)
  +b10: Bool = vec_all_true(n,wf_mult_bounds_vec(n,n,m,ivs))
  +b11: Bool = wf_pair_grid_bool(6n,n,m,pr,sr)
  +b12: Bool = vec_all_true(n,wf_group_bounds_vec(n,n,m,ivs))
  +t11: Bool = Bool.and(b11,b12)
  +t10: Bool = Bool.and(b10,t11)
  +t9: Bool = Bool.and(b9,t10)
  +t8: Bool = Bool.and(b8,t9)
  +t7: Bool = Bool.and(b7,t8)
  +t6: Bool = Bool.and(b6,t7)
  +t5: Bool = Bool.and(b5,t6)
  +t4: Bool = Bool.and(b4,t5)
  +t3: Bool = Bool.and(b3,t4)
  +t2: Bool = Bool.and(b2,t3)
  +t1: Bool = Bool.and(b1,t2)
  +hb12: {b12 == True{} : Bool} =
    Lookup.and_right(b11,b12,Lookup.and_right(b10,t11,Lookup.and_right(b9,t10,Lookup.and_right(b8,t9,
      Lookup.and_right(b7,t8,Lookup.and_right(b6,t7,Lookup.and_right(b5,t6,Lookup.and_right(b4,t5,
        Lookup.and_right(b3,t4,Lookup.and_right(b2,t3,Lookup.and_right(b1,t2,Lookup.and_right(b0,t1,
          wf_ok(n,m,wf)))))))))))))
  +hget: {wf_group_bounds_at(n,m,Finite.get(Index.At(n),n,ivs,d)) == True{} : Bool} =
    Equal.trans(Bool,wf_group_bounds_at(n,m,Finite.get(Index.At(n),n,ivs,d)),
      Finite.get(Bool,n,wf_group_bounds_vec(n,n,m,ivs),d),True{},
      Equal.sym(Bool,Finite.get(Bool,n,wf_group_bounds_vec(n,n,m,ivs),d),
        wf_group_bounds_at(n,m,Finite.get(Index.At(n),n,ivs,d)),
        get_wf_group_bounds_vec(n,n,m,ivs,d)),
      vec_all_at(n,wf_group_bounds_vec(n,n,m,ivs),hb12,d))
  DecideWF.valid_range_sound(group_at(n,m,d),
    Equal.trans(Bool,wf_group_bounds_at(n,m,d),wf_group_bounds_at(n,m,Finite.get(Index.At(n),n,ivs,d)),True{},
      Equal.cong(Index.At(n),Bool,x => wf_group_bounds_at(n,m,x),d,Finite.get(Index.At(n),n,ivs,d),
        Equal.sym(Index.At(n),Finite.get(Index.At(n),n,ivs,d),d,get_indices_vec(n,d))),
      hget))

def wf_root_ref_basic(+n: Nat, +m: Core<n>, +wf: WellFormed<n,m>) ->
    {row_ref(n,m,core_root(n,m)) == FamilyRef.Basic{} : FamilyRef.Reference<Index.At(n)>}:
  +pr: Finite.Vec(Nat,n) = wf_parent_ranks(n,m,wf)
  +sr: Finite.Vec(Nat,n) = wf_super_ranks(n,m,wf)
  +ivs: Finite.Vec(Index.At(n),n) = indices_vec(n)
  +b0: Bool = vec_all_true(n,wf_root_origin_vec(n,n,m,ivs))
  +b1: Bool = wf_root_shape_bool(n,m)
  +b2: Bool = vec_all_true(n,wf_prim_shape_vec(n,n,m,ivs))
  +b3: Bool = wf_pair_grid_bool(0n,n,m,pr,sr)
  +b4: Bool = vec_all_true(n,wf_parentless_abs_vec(n,n,m,ivs))
  +b5: Bool = wf_pair_grid_bool(1n,n,m,pr,sr)
  +b6: Bool = wf_pair_grid_bool(2n,n,m,pr,sr)
  +b7: Bool = wf_pair_grid_bool(3n,n,m,pr,sr)
  +b8: Bool = wf_pair_grid_bool(4n,n,m,pr,sr)
  +b9: Bool = wf_pair_grid_bool(5n,n,m,pr,sr)
  +b10: Bool = vec_all_true(n,wf_mult_bounds_vec(n,n,m,ivs))
  +b11: Bool = wf_pair_grid_bool(6n,n,m,pr,sr)
  +b12: Bool = vec_all_true(n,wf_group_bounds_vec(n,n,m,ivs))
  +t2: Bool = Bool.and(b2,Bool.and(b3,Bool.and(b4,Bool.and(b5,Bool.and(b6,Bool.and(b7,Bool.and(b8,Bool.and(b9,Bool.and(b10,Bool.and(b11,b12))))))))))
  +t1: Bool = Bool.and(b1,t2)
  +hb1: {b1 == True{} : Bool} = Lookup.and_left(b1,t2,Lookup.and_right(b0,t1,wf_ok(n,m,wf)))
  +r: Index.At(n) = core_root(n,m)
  +rs_t2: Bool = Bool.and(is_none_idx(n,row_super(n,m,r)),Bool.not(row_abstract(n,m,r)))
  +rs_t1: Bool = Bool.and(ref_is_basic(n,row_ref(n,m,r)),rs_t2)
  +hrs1: {rs_t1 == True{} : Bool} = Lookup.and_right(is_none_idx(n,row_parent(n,m,r)),rs_t1,hb1)
  ref_is_basic_sound(n,row_ref(n,m,r),Lookup.and_left(ref_is_basic(n,row_ref(n,m,r)),rs_t2,hrs1))

def wf_parentless_abstract(+n: Nat, +m: Core<n>, +wf: WellFormed<n,m>,
    +c: Index.At(n),
    hp_none: {row_parent(n,m,c) == None{} : Maybe<&2,Index.At(n)>},
    hne_root: {c == core_root(n,m) : Index.At(n)} -> Empty) ->
    {row_abstract(n,m,c) == True{} : Bool}:
  +pr: Finite.Vec(Nat,n) = wf_parent_ranks(n,m,wf)
  +sr: Finite.Vec(Nat,n) = wf_super_ranks(n,m,wf)
  +ivs: Finite.Vec(Index.At(n),n) = indices_vec(n)
  +b0: Bool = vec_all_true(n,wf_root_origin_vec(n,n,m,ivs))
  +b1: Bool = wf_root_shape_bool(n,m)
  +b2: Bool = vec_all_true(n,wf_prim_shape_vec(n,n,m,ivs))
  +b3: Bool = wf_pair_grid_bool(0n,n,m,pr,sr)
  +b4: Bool = vec_all_true(n,wf_parentless_abs_vec(n,n,m,ivs))
  +b5: Bool = wf_pair_grid_bool(1n,n,m,pr,sr)
  +b6: Bool = wf_pair_grid_bool(2n,n,m,pr,sr)
  +b7: Bool = wf_pair_grid_bool(3n,n,m,pr,sr)
  +b8: Bool = wf_pair_grid_bool(4n,n,m,pr,sr)
  +b9: Bool = wf_pair_grid_bool(5n,n,m,pr,sr)
  +b10: Bool = vec_all_true(n,wf_mult_bounds_vec(n,n,m,ivs))
  +b11: Bool = wf_pair_grid_bool(6n,n,m,pr,sr)
  +b12: Bool = vec_all_true(n,wf_group_bounds_vec(n,n,m,ivs))
  +t5: Bool = Bool.and(b5,Bool.and(b6,Bool.and(b7,Bool.and(b8,Bool.and(b9,Bool.and(b10,Bool.and(b11,b12)))))))
  +t4: Bool = Bool.and(b4,t5)
  +t3: Bool = Bool.and(b3,t4)
  +t2: Bool = Bool.and(b2,t3)
  +t1: Bool = Bool.and(b1,t2)
  +hb4: {b4 == True{} : Bool} =
    Lookup.and_left(b4,t5,Lookup.and_right(b3,t4,Lookup.and_right(b2,t3,Lookup.and_right(b1,t2,Lookup.and_right(b0,t1,wf_ok(n,m,wf))))))
  +r: Index.At(n) = core_root(n,m)
  +hget: {wf_parentless_abs_at(n,m,Finite.get(Index.At(n),n,ivs,c)) == True{} : Bool} =
    Equal.trans(Bool,wf_parentless_abs_at(n,m,Finite.get(Index.At(n),n,ivs,c)),
      Finite.get(Bool,n,wf_parentless_abs_vec(n,n,m,ivs),c),True{},
      Equal.sym(Bool,Finite.get(Bool,n,wf_parentless_abs_vec(n,n,m,ivs),c),
        wf_parentless_abs_at(n,m,Finite.get(Index.At(n),n,ivs,c)),
        get_wf_parentless_abs_vec(n,n,m,ivs,c)),
      vec_all_at(n,wf_parentless_abs_vec(n,n,m,ivs),hb4,c))
  +hc: {wf_parentless_abs_at(n,m,c) == True{} : Bool} =
    Equal.trans(Bool,wf_parentless_abs_at(n,m,c),wf_parentless_abs_at(n,m,Finite.get(Index.At(n),n,ivs,c)),True{},
      Equal.cong(Index.At(n),Bool,x => wf_parentless_abs_at(n,m,x),c,Finite.get(Index.At(n),n,ivs,c),
        Equal.sym(Index.At(n),Finite.get(Index.At(n),n,ivs,c),c,get_indices_vec(n,c))),
      hget)
  DecideWF.imp_sound(Bool.and(is_none_idx(n,row_parent(n,m,c)),Bool.not(idx_eq(n,c,r))),
    row_abstract(n,m,c),hc,
    Lookup.and_join(is_none_idx(n,row_parent(n,m,c)),Bool.not(idx_eq(n,c,r)),
      is_none_idx_complete(n,row_parent(n,m,c),hp_none),
      ne_idx_not_bool(n,c,r,idx_eq(n,c,r),{==},hne_root)))

# [proof->req~clafer-effective-core~1]
def wf_to_family_wf(+n: Nat, +m: Core<n>, +wf: WellFormed<n,m>) ->
    FamWF.WellFormed<Index.At(n),core_family(n,m)>:
  +pr: Finite.Vec(Nat,n) = wf_parent_ranks(n,m,wf)
  +sr: Finite.Vec(Nat,n) = wf_super_ranks(n,m,wf)
  +ivs: Finite.Vec(Index.At(n),n) = indices_vec(n)
  +b0: Bool = vec_all_true(n,wf_root_origin_vec(n,n,m,ivs))
  +b1: Bool = wf_root_shape_bool(n,m)
  +b2: Bool = vec_all_true(n,wf_prim_shape_vec(n,n,m,ivs))
  +b3: Bool = wf_pair_grid_bool(0n,n,m,pr,sr)
  +b4: Bool = vec_all_true(n,wf_parentless_abs_vec(n,n,m,ivs))
  +b5: Bool = wf_pair_grid_bool(1n,n,m,pr,sr)
  +b6: Bool = wf_pair_grid_bool(2n,n,m,pr,sr)
  +b7: Bool = wf_pair_grid_bool(3n,n,m,pr,sr)
  +b8: Bool = wf_pair_grid_bool(4n,n,m,pr,sr)
  +b9: Bool = wf_pair_grid_bool(5n,n,m,pr,sr)
  +b10: Bool = vec_all_true(n,wf_mult_bounds_vec(n,n,m,ivs))
  +b11: Bool = wf_pair_grid_bool(6n,n,m,pr,sr)
  +b12: Bool = vec_all_true(n,wf_group_bounds_vec(n,n,m,ivs))
  +t11: Bool = Bool.and(b11,b12)
  +t10: Bool = Bool.and(b10,t11)
  +t9: Bool = Bool.and(b9,t10)
  +t8: Bool = Bool.and(b8,t9)
  +t7: Bool = Bool.and(b7,t8)
  +t6: Bool = Bool.and(b6,t7)
  +t5: Bool = Bool.and(b5,t6)
  +t4: Bool = Bool.and(b4,t5)
  +t3: Bool = Bool.and(b3,t4)
  +t2: Bool = Bool.and(b2,t3)
  +t1: Bool = Bool.and(b1,t2)
  +hb0: {b0 == True{} : Bool} = Lookup.and_left(b0,t1,wf_ok(n,m,wf))
  +h1: {t1 == True{} : Bool} = Lookup.and_right(b0,t1,wf_ok(n,m,wf))
  +hb1: {b1 == True{} : Bool} = Lookup.and_left(b1,t2,h1)
  +h2: {t2 == True{} : Bool} = Lookup.and_right(b1,t2,h1)
  +hb2: {b2 == True{} : Bool} = Lookup.and_left(b2,t3,h2)
  +h3: {t3 == True{} : Bool} = Lookup.and_right(b2,t3,h2)
  +hb3: {b3 == True{} : Bool} = Lookup.and_left(b3,t4,h3)
  +h4: {t4 == True{} : Bool} = Lookup.and_right(b3,t4,h3)
  +hb4: {b4 == True{} : Bool} = Lookup.and_left(b4,t5,h4)
  +h5: {t5 == True{} : Bool} = Lookup.and_right(b4,t5,h4)
  +hb5: {b5 == True{} : Bool} = Lookup.and_left(b5,t6,h5)
  +h6: {t6 == True{} : Bool} = Lookup.and_right(b5,t6,h5)
  +hb6: {b6 == True{} : Bool} = Lookup.and_left(b6,t7,h6)
  +h7: {t7 == True{} : Bool} = Lookup.and_right(b6,t7,h6)
  +hb7: {b7 == True{} : Bool} = Lookup.and_left(b7,t8,h7)
  +h8: {t8 == True{} : Bool} = Lookup.and_right(b7,t8,h7)
  +h9: {t9 == True{} : Bool} = Lookup.and_right(b8,t9,h8)
  +h10: {t10 == True{} : Bool} = Lookup.and_right(b9,t10,h9)
  +hb10: {b10 == True{} : Bool} = Lookup.and_left(b10,t11,h10)
  +r: Index.At(n) = core_root(n,m)
  +rs_t1: Bool = Bool.and(ref_is_basic(n,row_ref(n,m,r)),Bool.and(is_none_idx(n,row_super(n,m,r)),Bool.not(row_abstract(n,m,r))))
  +rs_t2: Bool = Bool.and(is_none_idx(n,row_super(n,m,r)),Bool.not(row_abstract(n,m,r)))
  +hrs1: {rs_t1 == True{} : Bool} = Lookup.and_right(is_none_idx(n,row_parent(n,m,r)),rs_t1,hb1)
  +hrs2: {rs_t2 == True{} : Bool} = Lookup.and_right(ref_is_basic(n,row_ref(n,m,r)),rs_t2,hrs1)
  FamWF.WellFormed{
    c => (
      +hget: {wf_root_origin_at(n,m,Finite.get(Index.At(n),n,ivs,c)) == True{} : Bool} =
        Equal.trans(Bool,wf_root_origin_at(n,m,Finite.get(Index.At(n),n,ivs,c)),
          Finite.get(Bool,n,wf_root_origin_vec(n,n,m,ivs),c),True{},
          Equal.sym(Bool,Finite.get(Bool,n,wf_root_origin_vec(n,n,m,ivs),c),
            wf_root_origin_at(n,m,Finite.get(Index.At(n),n,ivs,c)),
            get_wf_root_origin_vec(n,n,m,ivs,c)),
          vec_all_at(n,wf_root_origin_vec(n,n,m,ivs),hb0,c))
      +hc: {wf_root_origin_at(n,m,c) == True{} : Bool} =
        Equal.trans(Bool,wf_root_origin_at(n,m,c),wf_root_origin_at(n,m,Finite.get(Index.At(n),n,ivs,c)),True{},
          Equal.cong(Index.At(n),Bool,x => wf_root_origin_at(n,m,x),c,Finite.get(Index.At(n),n,ivs,c),
            Equal.sym(Index.At(n),Finite.get(Index.At(n),n,ivs,c),c,get_indices_vec(n,c))),
          hget)
      +hsame_b: {DecideWF.is_synth_root(row_origin(n,m,c)) == idx_eq(n,c,r) : Bool} =
        Lookup.bool_eq_sound(DecideWF.is_synth_root(row_origin(n,m,c)),idx_eq(n,c,r),hc)
      (horig => idx_eq_sound(n,c,r,
          Equal.trans(Bool,idx_eq(n,c,r),DecideWF.is_synth_root(row_origin(n,m,c)),True{},
            Equal.sym(Bool,DecideWF.is_synth_root(row_origin(n,m,c)),idx_eq(n,c,r),hsame_b),
            Equal.cong(Syntax.Origin,Bool,DecideWF.is_synth_root,row_origin(n,m,c),Syntax.SyntheticRoot{},horig))),
       hcr => DecideWF.is_synth_root_sound(row_origin(n,m,c),
          Equal.trans(Bool,DecideWF.is_synth_root(row_origin(n,m,c)),idx_eq(n,c,r),True{},
            hsame_b,idx_eq_complete(n,c,r,hcr))))
    ),
    FamWF.RootShape{
      is_none_idx_sound(n,row_parent(n,m,r),Lookup.and_left(is_none_idx(n,row_parent(n,m,r)),rs_t1,hb1)),
      ref_is_basic_sound(n,row_ref(n,m,r),Lookup.and_left(ref_is_basic(n,row_ref(n,m,r)),rs_t2,hrs1)),
      is_none_idx_sound(n,row_super(n,m,r),Lookup.and_left(is_none_idx(n,row_super(n,m,r)),Bool.not(row_abstract(n,m,r)),hrs2)),
      not_true_to_false(row_abstract(n,m,r),Lookup.and_right(is_none_idx(n,row_super(n,m,r)),Bool.not(row_abstract(n,m,r)),hrs2))
    },
    c => dom => horig => (
      +hget: {wf_prim_shape_at(n,m,Finite.get(Index.At(n),n,ivs,c)) == True{} : Bool} =
        Equal.trans(Bool,wf_prim_shape_at(n,m,Finite.get(Index.At(n),n,ivs,c)),
          Finite.get(Bool,n,wf_prim_shape_vec(n,n,m,ivs),c),True{},
          Equal.sym(Bool,Finite.get(Bool,n,wf_prim_shape_vec(n,n,m,ivs),c),
            wf_prim_shape_at(n,m,Finite.get(Index.At(n),n,ivs,c)),
            get_wf_prim_shape_vec(n,n,m,ivs,c)),
          vec_all_at(n,wf_prim_shape_vec(n,n,m,ivs),hb2,c))
      +hc: {wf_prim_shape_at(n,m,c) == True{} : Bool} =
        Equal.trans(Bool,wf_prim_shape_at(n,m,c),wf_prim_shape_at(n,m,Finite.get(Index.At(n),n,ivs,c)),True{},
          Equal.cong(Index.At(n),Bool,x => wf_prim_shape_at(n,m,x),c,Finite.get(Index.At(n),n,ivs,c),
            Equal.sym(Index.At(n),Finite.get(Index.At(n),n,ivs,c),c,get_indices_vec(n,c))),
          hget)
      +hbody: {wf_prim_body_bool(n,m,c) == True{} : Bool} =
        Equal.trans(Bool,wf_prim_body_bool(n,m,c),wf_prim_shape_at(n,m,c),True{},
          Equal.cong(Syntax.Origin,Bool,o => wf_prim_origin_check(n,m,c,o),
            Syntax.Primitive{dom},row_origin(n,m,c),
            Equal.sym(Syntax.Origin,row_origin(n,m,c),Syntax.Primitive{dom},horig)),
          hc)
      +pt: Bool = Bool.and(ref_is_basic(n,row_ref(n,m,c)),is_none_idx(n,row_super(n,m,c)))
      +hpt: {pt == True{} : Bool} = Lookup.and_right(opt_idx_eq(n,row_parent(n,m,c),Some{r}),pt,hbody)
      FamWF.PrimitiveShape{
        opt_idx_eq_sound(n,row_parent(n,m,c),Some{r},Lookup.and_left(opt_idx_eq(n,row_parent(n,m,c),Some{r}),pt,hbody)),
        ref_is_basic_sound(n,row_ref(n,m,c),Lookup.and_left(ref_is_basic(n,row_ref(n,m,c)),is_none_idx(n,row_super(n,m,c)),hpt)),
        is_none_idx_sound(n,row_super(n,m,c),Lookup.and_right(ref_is_basic(n,row_ref(n,m,c)),is_none_idx(n,row_super(n,m,c)),hpt))
      }
    ),
    c => c2 => dom => hc1 => hc2 =>
      idx_eq_sound(n,c,c2,
        DecideWF.imp_sound(DecideWF.same_prim_origin(row_origin(n,m,c),row_origin(n,m,c2)),idx_eq(n,c,c2),
          wf_pair_grid_at(0n,n,m,pr,sr,hb3,c,c2),
          DecideWF.same_prim_origin_complete(row_origin(n,m,c),row_origin(n,m,c2),dom,hc1,hc2))),
    c => hp_none => hne_root => (
      +hget: {wf_parentless_abs_at(n,m,Finite.get(Index.At(n),n,ivs,c)) == True{} : Bool} =
        Equal.trans(Bool,wf_parentless_abs_at(n,m,Finite.get(Index.At(n),n,ivs,c)),
          Finite.get(Bool,n,wf_parentless_abs_vec(n,n,m,ivs),c),True{},
          Equal.sym(Bool,Finite.get(Bool,n,wf_parentless_abs_vec(n,n,m,ivs),c),
            wf_parentless_abs_at(n,m,Finite.get(Index.At(n),n,ivs,c)),
            get_wf_parentless_abs_vec(n,n,m,ivs,c)),
          vec_all_at(n,wf_parentless_abs_vec(n,n,m,ivs),hb4,c))
      +hc: {wf_parentless_abs_at(n,m,c) == True{} : Bool} =
        Equal.trans(Bool,wf_parentless_abs_at(n,m,c),wf_parentless_abs_at(n,m,Finite.get(Index.At(n),n,ivs,c)),True{},
          Equal.cong(Index.At(n),Bool,x => wf_parentless_abs_at(n,m,x),c,Finite.get(Index.At(n),n,ivs,c),
            Equal.sym(Index.At(n),Finite.get(Index.At(n),n,ivs,c),c,get_indices_vec(n,c))),
          hget)
      DecideWF.imp_sound(Bool.and(is_none_idx(n,row_parent(n,m,c)),Bool.not(idx_eq(n,c,r))),
        row_abstract(n,m,c),hc,
        Lookup.and_join(is_none_idx(n,row_parent(n,m,c)),Bool.not(idx_eq(n,c,r)),
          is_none_idx_complete(n,row_parent(n,m,c),hp_none),
          ne_idx_not_bool(n,c,r,idx_eq(n,c,r),{==},hne_root)))
    ),
    c => p => hp_some => habs =>
      DecideWF.imp_sound(Bool.and(opt_idx_eq(n,row_parent(n,m,c),Some{p}),row_abstract(n,m,c)),
        row_abstract(n,m,p),
        wf_pair_grid_at(1n,n,m,pr,sr,hb5,c,p),
        Lookup.and_join(opt_idx_eq(n,row_parent(n,m,c),Some{p}),row_abstract(n,m,c),
          opt_idx_eq_complete(n,row_parent(n,m,c),Some{p},hp_some),habs)),
    c => s => hs_some =>
      Kinds.sound(FamilyRef.kind(Index.At(n),row_ref(n,m,c)),FamilyRef.kind(Index.At(n),row_ref(n,m,s)),
        DecideWF.imp_sound(opt_idx_eq(n,row_super(n,m,c),Some{s}),
          Kinds.check(FamilyRef.kind(Index.At(n),row_ref(n,m,c)),FamilyRef.kind(Index.At(n),row_ref(n,m,s))),
          wf_pair_grid_at(2n,n,m,pr,sr,hb6,c,s),
          opt_idx_eq_complete(n,row_super(n,m,c),Some{s},hs_some))),
    c => s => hs_some => hsp_not_none =>
      opt_idx_eq_sound(n,row_parent(n,m,c),row_parent(n,m,s),
        DecideWF.imp_sound(Bool.and(opt_idx_eq(n,row_super(n,m,c),Some{s}),Bool.not(is_none_idx(n,row_parent(n,m,s)))),
          opt_idx_eq(n,row_parent(n,m,c),row_parent(n,m,s)),
          wf_pair_grid_at(3n,n,m,pr,sr,hb7,c,s),
          Lookup.and_join(opt_idx_eq(n,row_super(n,m,c),Some{s}),Bool.not(is_none_idx(n,row_parent(n,m,s))),
            opt_idx_eq_complete(n,row_super(n,m,c),Some{s},hs_some),
            ne_none_idx_not_bool(n,row_parent(n,m,s),hsp_not_none)))),
    FamRank.Ranked{
      Fn.Code{rank_fn(n,pr)},
      c => (Finite.get(Nat,n,pr,c),{==}),
      c => p => hp => FamRank.Strict{wf_parent_strict(n,m,wf,c,p,hp)}
    },
    FamRank.Ranked{
      Fn.Code{rank_fn(n,sr)},
      c => (Finite.get(Nat,n,sr,c),{==}),
      c => s => hs => FamRank.Strict{wf_super_strict(n,m,wf,c,s,hs)}
    },
    c => (
      +hget: {wf_mult_bounds_at(n,m,Finite.get(Index.At(n),n,ivs,c)) == True{} : Bool} =
        Equal.trans(Bool,wf_mult_bounds_at(n,m,Finite.get(Index.At(n),n,ivs,c)),
          Finite.get(Bool,n,wf_mult_bounds_vec(n,n,m,ivs),c),True{},
          Equal.sym(Bool,Finite.get(Bool,n,wf_mult_bounds_vec(n,n,m,ivs),c),
            wf_mult_bounds_at(n,m,Finite.get(Index.At(n),n,ivs,c)),
            get_wf_mult_bounds_vec(n,n,m,ivs,c)),
          vec_all_at(n,wf_mult_bounds_vec(n,n,m,ivs),hb10,c))
      Family.ValidBounds{
        DecideWF.valid_range_sound(row_mult(n,m,c),
          Equal.trans(Bool,wf_mult_bounds_at(n,m,c),wf_mult_bounds_at(n,m,Finite.get(Index.At(n),n,ivs,c)),True{},
            Equal.cong(Index.At(n),Bool,x => wf_mult_bounds_at(n,m,x),c,Finite.get(Index.At(n),n,ivs,c),
              Equal.sym(Index.At(n),Finite.get(Index.At(n),n,ivs,c),c,get_indices_vec(n,c))),
            hget))
      }
    )
  }

# Counterexample-refutation introduction for WellFormed<n,m> (each affine field consumed <= 1 time).
def bool_eq_complete(+a: Bool, +b: Bool, same: {a == b : Bool}) -> {Lookup.bool_eq(a,b) == True{} : Bool}:
  %same : {Lookup.bool_eq(a,_) == True{} : Bool}
  Lookup.bool_eq_refl(a)

def imp_complete_false(-a: Bool, -b: Bool, ha: {a == False{} : Bool}) -> {DecideWF.imp_bool(a,b) == True{} : Bool}:
  %Equal.sym(Bool,a,False{},ha) : {DecideWF.imp_bool(_,b) == True{} : Bool}
  {==}

def imp_complete_true(+a: Bool, -b: Bool, hb: {b == True{} : Bool}) -> {DecideWF.imp_bool(a,b) == True{} : Bool}:
  match a:
    case False{}: {==}
    case True{}: hb

def imp_refute(+a: Bool, +b: Bool, hbad: {DecideWF.imp_bool(a,b) == False{} : Bool},
    prove: @+ha: {a == True{} : Bool} -> {b == True{} : Bool}) -> Empty:
  match a:
    case False{}: Logic.false_true(Equal.sym(Bool,True{},False{},hbad))
    case True{}:
      Logic.false_true(Equal.trans(Bool,False{},b,True{},
        Equal.sym(Bool,b,False{},hbad),prove({==})))

def root_origin_clause_true(+n: Nat, +m: Core<n>, +c: Index.At(n), +sflag: Bool, +iflag: Bool,
    +hs: {DecideWF.is_synth_root(row_origin(n,m,c)) == sflag : Bool},
    +hi: {idx_eq(n,c,core_root(n,m)) == iflag : Bool},
    iff_pair: ({row_origin(n,m,c) == Syntax.SyntheticRoot{} : Syntax.Origin} -> {c == core_root(n,m) : Index.At(n)}) &
      ({c == core_root(n,m) : Index.At(n)} -> {row_origin(n,m,c) == Syntax.SyntheticRoot{} : Syntax.Origin})) ->
    {wf_root_origin_at(n,m,c) == True{} : Bool}:
  match sflag:
    case True{}:
      match iff_pair:
        case (to_r,from_r):
          +hcr: {c == core_root(n,m) : Index.At(n)} = to_r(DecideWF.is_synth_root_sound(row_origin(n,m,c),hs))
          bool_eq_complete(DecideWF.is_synth_root(row_origin(n,m,c)),idx_eq(n,c,core_root(n,m)),
            Equal.trans(Bool,DecideWF.is_synth_root(row_origin(n,m,c)),True{},idx_eq(n,c,core_root(n,m)),
              hs,Equal.sym(Bool,idx_eq(n,c,core_root(n,m)),True{},idx_eq_complete(n,c,core_root(n,m),hcr))))
    case False{}:
      match iflag:
        case False{}:
          bool_eq_complete(DecideWF.is_synth_root(row_origin(n,m,c)),idx_eq(n,c,core_root(n,m)),
            Equal.trans(Bool,DecideWF.is_synth_root(row_origin(n,m,c)),False{},idx_eq(n,c,core_root(n,m)),
              hs,Equal.sym(Bool,idx_eq(n,c,core_root(n,m)),False{},hi)))
        case True{}:
          match iff_pair:
            case (to_r,from_r):
              +horig: {row_origin(n,m,c) == Syntax.SyntheticRoot{} : Syntax.Origin} =
                from_r(idx_eq_sound(n,c,core_root(n,m),hi))
              Index.absurd({wf_root_origin_at(n,m,c) == True{} : Bool},
                Logic.false_true(Equal.trans(Bool,False{},DecideWF.is_synth_root(row_origin(n,m,c)),True{},
                  Equal.sym(Bool,DecideWF.is_synth_root(row_origin(n,m,c)),False{},hs),
                  Equal.cong(Syntax.Origin,Bool,DecideWF.is_synth_root,row_origin(n,m,c),Syntax.SyntheticRoot{},horig))))

def with_root_shape(-C: Data, -fam: Family.Code<C>, -R: Type,
    rs: FamWF.RootShape<C,fam>,
    k: Family.ParentAt(C,fam,Family.root(C,fam),None{}) ->
       Family.ReferenceAt(C,fam,Family.root(C,fam),FamilyRef.Basic{}) ->
       Family.SuperAt(C,fam,Family.root(C,fam),None{}) ->
       Family.AbstractAt(C,fam,Family.root(C,fam),False{}) -> R) -> R:
  match rs:
    case FamWF.RootShape{hp,hr,hs,ha}: k(hp,hr,hs,ha)

def with_prim_shape(-C: Data, -fam: Family.Code<C>, -c: C, -R: Type,
    ps: FamWF.PrimitiveShape<C,fam,c>,
    k: Family.ParentAt(C,fam,c,Some{Family.root(C,fam)}) ->
       Family.ReferenceAt(C,fam,c,FamilyRef.Basic{}) ->
       Family.SuperAt(C,fam,c,None{}) -> R) -> R:
  match ps:
    case FamWF.PrimitiveShape{hp,hr,hs}: k(hp,hr,hs)

def with_fam_wf(-C: Data, -fam: Family.Code<C>, -R: Type,
    valid: FamWF.WellFormed<C,fam>,
    k: (@+c: C -> ((Family.OriginAt(C,fam,c,Syntax.SyntheticRoot{}) -> {c == Family.root(C,fam) : C}) &
         ({c == Family.root(C,fam) : C} -> Family.OriginAt(C,fam,c,Syntax.SyntheticRoot{})))) ->
       FamWF.RootShape<C,fam> ->
       (@+c: C -> @+d: Syntax.PrimitiveDomain -> Family.OriginAt(C,fam,c,Syntax.Primitive{d}) -> FamWF.PrimitiveShape<C,fam,c>) ->
       (@+c: C -> @+c2: C -> @+d: Syntax.PrimitiveDomain -> Family.OriginAt(C,fam,c,Syntax.Primitive{d}) -> Family.OriginAt(C,fam,c2,Syntax.Primitive{d}) -> {c == c2 : C}) ->
       (@+c: C -> Family.ParentAt(C,fam,c,None{}) -> ({c == Family.root(C,fam) : C} -> Empty) -> Family.AbstractAt(C,fam,c,True{})) ->
       (@+c: C -> @+p: C -> Family.ParentAt(C,fam,c,Some{p}) -> Family.AbstractAt(C,fam,c,True{}) -> Family.AbstractAt(C,fam,p,True{})) ->
       (@+c: C -> @+s: C -> Family.SuperAt(C,fam,c,Some{s}) -> FamWF.CanExtend(C,fam,c,s)) ->
       (@+c: C -> @+s: C -> Family.SuperAt(C,fam,c,Some{s}) -> (Family.ParentAt(C,fam,s,None{}) -> Empty) -> Family.ParentSame(C,fam,c,s)) ->
       FamRank.Ranked<C,Family.parents(C,fam)> ->
       FamRank.Ranked<C,Family.supers(C,fam)> ->
       (@+c: C -> Family.BoundsAt(C,fam,c)) -> R) -> R:
  match valid:
    case FamWF.WellFormed{ro,rs,ps,up,pa,na,ik,ip,pr,sr,vb}:
      k(ro,rs,ps,up,pa,na,ik,ip,pr,sr,vb)

def prim_shape_clause_use(+n: Nat, +m: Core<n>, +c: Index.At(n), +dom: Syntax.PrimitiveDomain,
    horig: {row_origin(n,m,c) == Syntax.Primitive{dom} : Syntax.Origin},
    ps: FamWF.PrimitiveShape<Index.At(n),core_family(n,m),c>) ->
    {wf_prim_shape_at(n,m,c) == True{} : Bool}:
  with_prim_shape(Index.At(n),core_family(n,m),c,{wf_prim_shape_at(n,m,c) == True{} : Bool},ps,
    hp => hr => hs => (
      +hbody: {wf_prim_body_bool(n,m,c) == True{} : Bool} =
        Lookup.and_join(opt_idx_eq(n,row_parent(n,m,c),Some{core_root(n,m)}),
          Bool.and(ref_is_basic(n,row_ref(n,m,c)),is_none_idx(n,row_super(n,m,c))),
          opt_idx_eq_complete(n,row_parent(n,m,c),Some{core_root(n,m)},hp),
          Lookup.and_join(ref_is_basic(n,row_ref(n,m,c)),is_none_idx(n,row_super(n,m,c)),
            ref_is_basic_complete(n,row_ref(n,m,c),hr),
            is_none_idx_complete(n,row_super(n,m,c),hs)))
      Equal.trans(Bool,wf_prim_shape_at(n,m,c),wf_prim_body_bool(n,m,c),True{},
        Equal.cong(Syntax.Origin,Bool,o => wf_prim_origin_check(n,m,c,o),row_origin(n,m,c),Syntax.Primitive{dom},horig),
        hbody)
    ))

def prim_shape_clause_true(+n: Nat, +m: Core<n>, +c: Index.At(n), +orig: Syntax.Origin,
    +horig: {row_origin(n,m,c) == orig : Syntax.Origin},
    at_prim: @+d: Syntax.PrimitiveDomain ->
      {row_origin(n,m,c) == Syntax.Primitive{d} : Syntax.Origin} ->
      FamWF.PrimitiveShape<Index.At(n),core_family(n,m),c>) ->
    {wf_prim_shape_at(n,m,c) == True{} : Bool}:
  match orig:
    case Syntax.SyntheticRoot{}:
      Equal.cong(Syntax.Origin,Bool,o => wf_prim_origin_check(n,m,c,o),row_origin(n,m,c),Syntax.SyntheticRoot{},horig)
    case Syntax.User{}:
      Equal.cong(Syntax.Origin,Bool,o => wf_prim_origin_check(n,m,c,o),row_origin(n,m,c),Syntax.User{},horig)
    case Syntax.Primitive{dom}:
      prim_shape_clause_use(n,m,c,dom,horig,at_prim(dom,horig))

def same_prim_dom_sound(+da: Syntax.PrimitiveDomain, +db: Syntax.PrimitiveDomain,
    h: {DecideWF.prim_dom_eq(da,db) == True{} : Bool}) ->
    (&dom: Syntax.PrimitiveDomain -> ({Syntax.Primitive{da} == Syntax.Primitive{dom} : Syntax.Origin} & {Syntax.Primitive{db} == Syntax.Primitive{dom} : Syntax.Origin})):
  match da:
    case Syntax.IntDomain{}:
      match db:
        case Syntax.IntDomain{}: (Syntax.IntDomain{},({==},{==}))
        case Syntax.StringDomain{}: Index.absurd(&dom: Syntax.PrimitiveDomain -> ({Syntax.Primitive{Syntax.IntDomain{}} == Syntax.Primitive{dom} : Syntax.Origin} & {Syntax.Primitive{Syntax.StringDomain{}} == Syntax.Primitive{dom} : Syntax.Origin}),Logic.false_true(h))
        case Syntax.BoolDomain{}: Index.absurd(&dom: Syntax.PrimitiveDomain -> ({Syntax.Primitive{Syntax.IntDomain{}} == Syntax.Primitive{dom} : Syntax.Origin} & {Syntax.Primitive{Syntax.BoolDomain{}} == Syntax.Primitive{dom} : Syntax.Origin}),Logic.false_true(h))
    case Syntax.StringDomain{}:
      match db:
        case Syntax.IntDomain{}: Index.absurd(&dom: Syntax.PrimitiveDomain -> ({Syntax.Primitive{Syntax.StringDomain{}} == Syntax.Primitive{dom} : Syntax.Origin} & {Syntax.Primitive{Syntax.IntDomain{}} == Syntax.Primitive{dom} : Syntax.Origin}),Logic.false_true(h))
        case Syntax.StringDomain{}: (Syntax.StringDomain{},({==},{==}))
        case Syntax.BoolDomain{}: Index.absurd(&dom: Syntax.PrimitiveDomain -> ({Syntax.Primitive{Syntax.StringDomain{}} == Syntax.Primitive{dom} : Syntax.Origin} & {Syntax.Primitive{Syntax.BoolDomain{}} == Syntax.Primitive{dom} : Syntax.Origin}),Logic.false_true(h))
    case Syntax.BoolDomain{}:
      match db:
        case Syntax.IntDomain{}: Index.absurd(&dom: Syntax.PrimitiveDomain -> ({Syntax.Primitive{Syntax.BoolDomain{}} == Syntax.Primitive{dom} : Syntax.Origin} & {Syntax.Primitive{Syntax.IntDomain{}} == Syntax.Primitive{dom} : Syntax.Origin}),Logic.false_true(h))
        case Syntax.StringDomain{}: Index.absurd(&dom: Syntax.PrimitiveDomain -> ({Syntax.Primitive{Syntax.BoolDomain{}} == Syntax.Primitive{dom} : Syntax.Origin} & {Syntax.Primitive{Syntax.StringDomain{}} == Syntax.Primitive{dom} : Syntax.Origin}),Logic.false_true(h))
        case Syntax.BoolDomain{}: (Syntax.BoolDomain{},({==},{==}))

def same_prim_sound_witness(+a: Syntax.Origin, +b: Syntax.Origin,
    h: {DecideWF.same_prim_origin(a,b) == True{} : Bool}) ->
    (&dom: Syntax.PrimitiveDomain -> ({a == Syntax.Primitive{dom} : Syntax.Origin} & {b == Syntax.Primitive{dom} : Syntax.Origin})):
  match a:
    case Syntax.SyntheticRoot{}:
      Index.absurd(&dom: Syntax.PrimitiveDomain -> ({Syntax.SyntheticRoot{} == Syntax.Primitive{dom} : Syntax.Origin} & {b == Syntax.Primitive{dom} : Syntax.Origin}),Logic.false_true(h))
    case Syntax.User{}:
      Index.absurd(&dom: Syntax.PrimitiveDomain -> ({Syntax.User{} == Syntax.Primitive{dom} : Syntax.Origin} & {b == Syntax.Primitive{dom} : Syntax.Origin}),Logic.false_true(h))
    case Syntax.Primitive{da}:
      match b:
        case Syntax.SyntheticRoot{}:
          Index.absurd(&dom: Syntax.PrimitiveDomain -> ({Syntax.Primitive{da} == Syntax.Primitive{dom} : Syntax.Origin} & {Syntax.SyntheticRoot{} == Syntax.Primitive{dom} : Syntax.Origin}),Logic.false_true(h))
        case Syntax.User{}:
          Index.absurd(&dom: Syntax.PrimitiveDomain -> ({Syntax.Primitive{da} == Syntax.Primitive{dom} : Syntax.Origin} & {Syntax.User{} == Syntax.Primitive{dom} : Syntax.Origin}),Logic.false_true(h))
        case Syntax.Primitive{db}:
          same_prim_dom_sound(da,db,h)

def same_prim_eq_use(+n: Nat, +m: Core<n>, +c: Index.At(n), +o: Index.At(n),
    uniq_co: @+dom: Syntax.PrimitiveDomain ->
      {row_origin(n,m,c) == Syntax.Primitive{dom} : Syntax.Origin} ->
      {row_origin(n,m,o) == Syntax.Primitive{dom} : Syntax.Origin} ->
      {c == o : Index.At(n)},
    pw: &dom: Syntax.PrimitiveDomain ->
      ({row_origin(n,m,c) == Syntax.Primitive{dom} : Syntax.Origin} &
       {row_origin(n,m,o) == Syntax.Primitive{dom} : Syntax.Origin})) ->
    {idx_eq(n,c,o) == True{} : Bool}:
  match pw:
    case (dom,(hc,ho)): idx_eq_complete(n,c,o,uniq_co(dom,hc,ho))

def bounds_at_to_bool(+n: Nat, +m: Core<n>, +c: Index.At(n),
    mb: Family.BoundsAt(Index.At(n),core_family(n,m),c)) ->
    {wf_mult_bounds_at(n,m,c) == True{} : Bool}:
  match mb:
    case Family.ValidBounds{vb}: valid_range_to_bool(row_mult(n,m,c),vb)

def certify_core_wf(+n: Nat, +m: Core<n>,
    +pr: Finite.Vec(Nat,n), +sr: Finite.Vec(Nat,n),
    fam_wf: FamWF.WellFormed<Index.At(n),core_family(n,m)>,
    pr_dec: @+c: Index.At(n) -> @+p: Index.At(n) ->
      {row_parent(n,m,c) == Some{p} : Maybe<&2,Index.At(n)>} ->
      Order.LE(1n+Finite.get(Nat,n,pr,p),Finite.get(Nat,n,pr,c)),
    sr_dec: @+c: Index.At(n) -> @+s: Index.At(n) ->
      {row_super(n,m,c) == Some{s} : Maybe<&2,Index.At(n)>} ->
      Order.LE(1n+Finite.get(Nat,n,sr,s),Finite.get(Nat,n,sr,c)),
    id_inj: @+c1: Index.At(n) -> @+c2: Index.At(n) ->
      {id_at(n,m,c1) == id_at(n,m,c2) : Context.DeclId} -> {c1 == c2 : Index.At(n)
    },
    grp_valid: @+d: Index.At(n) -> Defaults.ValidRange(group_at(n,m,d))) ->
    WellFormed<n,m>:
  with_fam_wf(Index.At(n),core_family(n,m),WellFormed<n,m>,fam_wf,
    root_orig => rs_wf => prim_sh => uniq_prim => pless_abs => nest_abs => inh_kind => inh_par => pr_unused => sr_unused => mult_bds =>
    with_root_shape(Index.At(n),core_family(n,m),WellFormed<n,m>,rs_wf,
      rhp => rhr => rhs => rha => (
      +ivs: Finite.Vec(Index.At(n),n) = indices_vec(n)
      +r: Index.At(n) = core_root(n,m)
      +ok0: {vec_all_true(n,wf_root_origin_vec(n,n,m,ivs)) == True{} : Bool} =
        vec_certify_all(n,wf_root_origin_vec(n,n,m,ivs),i => hbad => (
          +c: Index.At(n) = Finite.get(Index.At(n),n,ivs,i)
          +hfalse: {wf_root_origin_at(n,m,c) == False{} : Bool} =
            Equal.trans(Bool,wf_root_origin_at(n,m,c),Finite.get(Bool,n,wf_root_origin_vec(n,n,m,ivs),i),False{},
              Equal.sym(Bool,Finite.get(Bool,n,wf_root_origin_vec(n,n,m,ivs),i),wf_root_origin_at(n,m,c),
                get_wf_root_origin_vec(n,n,m,ivs,i)),hbad)
          Logic.false_true(Equal.trans(Bool,False{},wf_root_origin_at(n,m,c),True{},
            Equal.sym(Bool,wf_root_origin_at(n,m,c),False{},hfalse),
            root_origin_clause_true(n,m,c,DecideWF.is_synth_root(row_origin(n,m,c)),idx_eq(n,c,r),{==},{==},root_orig(c))))
        ))
      +ok1: {wf_root_shape_bool(n,m) == True{} : Bool} =
        Lookup.and_join(is_none_idx(n,row_parent(n,m,r)),
          Bool.and(ref_is_basic(n,row_ref(n,m,r)),Bool.and(is_none_idx(n,row_super(n,m,r)),Bool.not(row_abstract(n,m,r)))),
          is_none_idx_complete(n,row_parent(n,m,r),rhp),
          Lookup.and_join(ref_is_basic(n,row_ref(n,m,r)),
            Bool.and(is_none_idx(n,row_super(n,m,r)),Bool.not(row_abstract(n,m,r))),
            ref_is_basic_complete(n,row_ref(n,m,r),rhr),
            Lookup.and_join(is_none_idx(n,row_super(n,m,r)),Bool.not(row_abstract(n,m,r)),
              is_none_idx_complete(n,row_super(n,m,r),rhs),
              Equal.cong(Bool,Bool,Bool.not,row_abstract(n,m,r),False{},rha))))
      +ok2: {vec_all_true(n,wf_prim_shape_vec(n,n,m,ivs)) == True{} : Bool} =
        vec_certify_all(n,wf_prim_shape_vec(n,n,m,ivs),i => hbad => (
          +c: Index.At(n) = Finite.get(Index.At(n),n,ivs,i)
          +hfalse: {wf_prim_shape_at(n,m,c) == False{} : Bool} =
            Equal.trans(Bool,wf_prim_shape_at(n,m,c),Finite.get(Bool,n,wf_prim_shape_vec(n,n,m,ivs),i),False{},
              Equal.sym(Bool,Finite.get(Bool,n,wf_prim_shape_vec(n,n,m,ivs),i),wf_prim_shape_at(n,m,c),
                get_wf_prim_shape_vec(n,n,m,ivs,i)),hbad)
          Logic.false_true(Equal.trans(Bool,False{},wf_prim_shape_at(n,m,c),True{},
            Equal.sym(Bool,wf_prim_shape_at(n,m,c),False{},hfalse),
            prim_shape_clause_true(n,m,c,row_origin(n,m,c),{==},d => hd => prim_sh(c,d,hd))))
        ))
      +ok3: {wf_pair_grid_bool(0n,n,m,pr,sr) == True{} : Bool} =
        certify_pair_grid(0n,n,m,pr,sr,c => o => hbad =>
          imp_refute(DecideWF.same_prim_origin(row_origin(n,m,c),row_origin(n,m,o)),idx_eq(n,c,o),hbad,
            hsame => same_prim_eq_use(n,m,c,o,dom => hc => ho => uniq_prim(c,o,dom,hc,ho),
              same_prim_sound_witness(row_origin(n,m,c),row_origin(n,m,o),hsame))))
      +ok4: {vec_all_true(n,wf_parentless_abs_vec(n,n,m,ivs)) == True{} : Bool} =
        vec_certify_all(n,wf_parentless_abs_vec(n,n,m,ivs),i => hbad => (
          +c: Index.At(n) = Finite.get(Index.At(n),n,ivs,i)
          +hfalse: {wf_parentless_abs_at(n,m,c) == False{} : Bool} =
            Equal.trans(Bool,wf_parentless_abs_at(n,m,c),Finite.get(Bool,n,wf_parentless_abs_vec(n,n,m,ivs),i),False{},
              Equal.sym(Bool,Finite.get(Bool,n,wf_parentless_abs_vec(n,n,m,ivs),i),wf_parentless_abs_at(n,m,c),
                get_wf_parentless_abs_vec(n,n,m,ivs,i)),hbad)
          imp_refute(Bool.and(is_none_idx(n,row_parent(n,m,c)),Bool.not(idx_eq(n,c,r))),
            row_abstract(n,m,c),hfalse,
            hand => pless_abs(c,
              is_none_idx_sound(n,row_parent(n,m,c),Lookup.and_left(is_none_idx(n,row_parent(n,m,c)),Bool.not(idx_eq(n,c,r)),hand)),
              hcr => Logic.false_true(Equal.trans(Bool,False{},idx_eq(n,c,r),True{},
                Equal.sym(Bool,idx_eq(n,c,r),False{},
                  not_true_to_false(idx_eq(n,c,r),Lookup.and_right(is_none_idx(n,row_parent(n,m,c)),Bool.not(idx_eq(n,c,r)),hand))),
                idx_eq_complete(n,c,r,hcr)))))
        ))
      +ok5: {wf_pair_grid_bool(1n,n,m,pr,sr) == True{} : Bool} =
        certify_pair_grid(1n,n,m,pr,sr,c => o => hbad =>
          imp_refute(Bool.and(opt_idx_eq(n,row_parent(n,m,c),Some{o}),row_abstract(n,m,c)),
            row_abstract(n,m,o),hbad,
            hand => nest_abs(c,o,
              opt_idx_eq_sound(n,row_parent(n,m,c),Some{o},Lookup.and_left(opt_idx_eq(n,row_parent(n,m,c),Some{o}),row_abstract(n,m,c),hand)),
              Lookup.and_right(opt_idx_eq(n,row_parent(n,m,c),Some{o}),row_abstract(n,m,c),hand))))
      +ok6: {wf_pair_grid_bool(2n,n,m,pr,sr) == True{} : Bool} =
        certify_pair_grid(2n,n,m,pr,sr,c => o => hbad =>
          imp_refute(opt_idx_eq(n,row_super(n,m,c),Some{o}),
            Kinds.check(FamilyRef.kind(Index.At(n),row_ref(n,m,c)),FamilyRef.kind(Index.At(n),row_ref(n,m,o))),hbad,
            hs => Kinds.complete(FamilyRef.kind(Index.At(n),row_ref(n,m,c)),FamilyRef.kind(Index.At(n),row_ref(n,m,o)),
              inh_kind(c,o,opt_idx_eq_sound(n,row_super(n,m,c),Some{o},hs)))))
      +ok7: {wf_pair_grid_bool(3n,n,m,pr,sr) == True{} : Bool} =
        certify_pair_grid(3n,n,m,pr,sr,c => o => hbad =>
          imp_refute(Bool.and(opt_idx_eq(n,row_super(n,m,c),Some{o}),Bool.not(is_none_idx(n,row_parent(n,m,o)))),
            opt_idx_eq(n,row_parent(n,m,c),row_parent(n,m,o)),hbad,
            hand => opt_idx_eq_complete(n,row_parent(n,m,c),row_parent(n,m,o),
              inh_par(c,o,
                opt_idx_eq_sound(n,row_super(n,m,c),Some{o},
                  Lookup.and_left(opt_idx_eq(n,row_super(n,m,c),Some{o}),Bool.not(is_none_idx(n,row_parent(n,m,o))),hand)),
                hp_none => Logic.false_true(Equal.trans(Bool,False{},is_none_idx(n,row_parent(n,m,o)),True{},
                  Equal.sym(Bool,is_none_idx(n,row_parent(n,m,o)),False{},
                    not_true_to_false(is_none_idx(n,row_parent(n,m,o)),
                      Lookup.and_right(opt_idx_eq(n,row_super(n,m,c),Some{o}),Bool.not(is_none_idx(n,row_parent(n,m,o))),hand))),
                  is_none_idx_complete(n,row_parent(n,m,o),hp_none)))))))
      +ok8: {wf_pair_grid_bool(4n,n,m,pr,sr) == True{} : Bool} =
        certify_pair_grid(4n,n,m,pr,sr,c => o => hbad =>
          imp_refute(opt_idx_eq(n,row_parent(n,m,c),Some{o}),
            DecideWF.is_le_nat(1n+Finite.get(Nat,n,pr,o),Finite.get(Nat,n,pr,c)),hbad,
            hp => le_to_bool(1n+Finite.get(Nat,n,pr,o),Finite.get(Nat,n,pr,c),
              pr_dec(c,o,opt_idx_eq_sound(n,row_parent(n,m,c),Some{o},hp)))))
      +ok9: {wf_pair_grid_bool(5n,n,m,pr,sr) == True{} : Bool} =
        certify_pair_grid(5n,n,m,pr,sr,c => o => hbad =>
          imp_refute(opt_idx_eq(n,row_super(n,m,c),Some{o}),
            DecideWF.is_le_nat(1n+Finite.get(Nat,n,sr,o),Finite.get(Nat,n,sr,c)),hbad,
            hs => le_to_bool(1n+Finite.get(Nat,n,sr,o),Finite.get(Nat,n,sr,c),
              sr_dec(c,o,opt_idx_eq_sound(n,row_super(n,m,c),Some{o},hs)))))
      +ok10: {vec_all_true(n,wf_mult_bounds_vec(n,n,m,ivs)) == True{} : Bool} =
        vec_certify_all(n,wf_mult_bounds_vec(n,n,m,ivs),i => hbad => (
          +c: Index.At(n) = Finite.get(Index.At(n),n,ivs,i)
          +hfalse: {wf_mult_bounds_at(n,m,c) == False{} : Bool} =
            Equal.trans(Bool,wf_mult_bounds_at(n,m,c),Finite.get(Bool,n,wf_mult_bounds_vec(n,n,m,ivs),i),False{},
              Equal.sym(Bool,Finite.get(Bool,n,wf_mult_bounds_vec(n,n,m,ivs),i),wf_mult_bounds_at(n,m,c),
                get_wf_mult_bounds_vec(n,n,m,ivs,i)),hbad)
          Logic.false_true(Equal.trans(Bool,False{},wf_mult_bounds_at(n,m,c),True{},
            Equal.sym(Bool,wf_mult_bounds_at(n,m,c),False{},hfalse),
            bounds_at_to_bool(n,m,c,mult_bds(c))))
        ))
      +ok11: {wf_pair_grid_bool(6n,n,m,pr,sr) == True{} : Bool} =
        certify_pair_grid(6n,n,m,pr,sr,c => o => hbad =>
          imp_refute(Lookup.id_eq(id_at(n,m,c),id_at(n,m,o)),idx_eq(n,c,o),hbad,
            hid => idx_eq_complete(n,c,o,id_inj(c,o,Lookup.id_eq_sound(id_at(n,m,c),id_at(n,m,o),hid)))))
      +ok12: {vec_all_true(n,wf_group_bounds_vec(n,n,m,ivs)) == True{} : Bool} =
        vec_certify_all(n,wf_group_bounds_vec(n,n,m,ivs),i => hbad => (
          +c: Index.At(n) = Finite.get(Index.At(n),n,ivs,i)
          +hfalse: {wf_group_bounds_at(n,m,c) == False{} : Bool} =
            Equal.trans(Bool,wf_group_bounds_at(n,m,c),Finite.get(Bool,n,wf_group_bounds_vec(n,n,m,ivs),i),False{},
              Equal.sym(Bool,Finite.get(Bool,n,wf_group_bounds_vec(n,n,m,ivs),i),wf_group_bounds_at(n,m,c),
                get_wf_group_bounds_vec(n,n,m,ivs,i)),hbad)
          Logic.false_true(Equal.trans(Bool,False{},wf_group_bounds_at(n,m,c),True{},
            Equal.sym(Bool,wf_group_bounds_at(n,m,c),False{},hfalse),
            valid_range_to_bool(group_at(n,m,c),grp_valid(c))))
        ))
      +b0: Bool = vec_all_true(n,wf_root_origin_vec(n,n,m,ivs))
      +b1: Bool = wf_root_shape_bool(n,m)
      +b2: Bool = vec_all_true(n,wf_prim_shape_vec(n,n,m,ivs))
      +b3: Bool = wf_pair_grid_bool(0n,n,m,pr,sr)
      +b4: Bool = vec_all_true(n,wf_parentless_abs_vec(n,n,m,ivs))
      +b5: Bool = wf_pair_grid_bool(1n,n,m,pr,sr)
      +b6: Bool = wf_pair_grid_bool(2n,n,m,pr,sr)
      +b7: Bool = wf_pair_grid_bool(3n,n,m,pr,sr)
      +b8: Bool = wf_pair_grid_bool(4n,n,m,pr,sr)
      +b9: Bool = wf_pair_grid_bool(5n,n,m,pr,sr)
      +b10: Bool = vec_all_true(n,wf_mult_bounds_vec(n,n,m,ivs))
      +b11: Bool = wf_pair_grid_bool(6n,n,m,pr,sr)
      +b12: Bool = vec_all_true(n,wf_group_bounds_vec(n,n,m,ivs))
      +j11: {Bool.and(b11,b12) == True{} : Bool} = Lookup.and_join(b11,b12,ok11,ok12)
      +j10: {Bool.and(b10,Bool.and(b11,b12)) == True{} : Bool} = Lookup.and_join(b10,Bool.and(b11,b12),ok10,j11)
      +j9: {Bool.and(b9,Bool.and(b10,Bool.and(b11,b12))) == True{} : Bool} = Lookup.and_join(b9,Bool.and(b10,Bool.and(b11,b12)),ok9,j10)
      +j8: {Bool.and(b8,Bool.and(b9,Bool.and(b10,Bool.and(b11,b12)))) == True{} : Bool} = Lookup.and_join(b8,Bool.and(b9,Bool.and(b10,Bool.and(b11,b12))),ok8,j9)
      +j7: {Bool.and(b7,Bool.and(b8,Bool.and(b9,Bool.and(b10,Bool.and(b11,b12))))) == True{} : Bool} = Lookup.and_join(b7,Bool.and(b8,Bool.and(b9,Bool.and(b10,Bool.and(b11,b12)))),ok7,j8)
      +j6: {Bool.and(b6,Bool.and(b7,Bool.and(b8,Bool.and(b9,Bool.and(b10,Bool.and(b11,b12)))))) == True{} : Bool} = Lookup.and_join(b6,Bool.and(b7,Bool.and(b8,Bool.and(b9,Bool.and(b10,Bool.and(b11,b12))))),ok6,j7)
      +j5: {Bool.and(b5,Bool.and(b6,Bool.and(b7,Bool.and(b8,Bool.and(b9,Bool.and(b10,Bool.and(b11,b12))))))) == True{} : Bool} = Lookup.and_join(b5,Bool.and(b6,Bool.and(b7,Bool.and(b8,Bool.and(b9,Bool.and(b10,Bool.and(b11,b12)))))),ok5,j6)
      +j4: {Bool.and(b4,Bool.and(b5,Bool.and(b6,Bool.and(b7,Bool.and(b8,Bool.and(b9,Bool.and(b10,Bool.and(b11,b12)))))))) == True{} : Bool} = Lookup.and_join(b4,Bool.and(b5,Bool.and(b6,Bool.and(b7,Bool.and(b8,Bool.and(b9,Bool.and(b10,Bool.and(b11,b12))))))),ok4,j5)
      +j3: {Bool.and(b3,Bool.and(b4,Bool.and(b5,Bool.and(b6,Bool.and(b7,Bool.and(b8,Bool.and(b9,Bool.and(b10,Bool.and(b11,b12))))))))) == True{} : Bool} = Lookup.and_join(b3,Bool.and(b4,Bool.and(b5,Bool.and(b6,Bool.and(b7,Bool.and(b8,Bool.and(b9,Bool.and(b10,Bool.and(b11,b12)))))))),ok3,j4)
      +j2: {Bool.and(b2,Bool.and(b3,Bool.and(b4,Bool.and(b5,Bool.and(b6,Bool.and(b7,Bool.and(b8,Bool.and(b9,Bool.and(b10,Bool.and(b11,b12)))))))))) == True{} : Bool} = Lookup.and_join(b2,Bool.and(b3,Bool.and(b4,Bool.and(b5,Bool.and(b6,Bool.and(b7,Bool.and(b8,Bool.and(b9,Bool.and(b10,Bool.and(b11,b12))))))))),ok2,j3)
      +j1: {Bool.and(b1,Bool.and(b2,Bool.and(b3,Bool.and(b4,Bool.and(b5,Bool.and(b6,Bool.and(b7,Bool.and(b8,Bool.and(b9,Bool.and(b10,Bool.and(b11,b12))))))))))) == True{} : Bool} = Lookup.and_join(b1,Bool.and(b2,Bool.and(b3,Bool.and(b4,Bool.and(b5,Bool.and(b6,Bool.and(b7,Bool.and(b8,Bool.and(b9,Bool.and(b10,Bool.and(b11,b12)))))))))),ok1,j2)
      WellFormed{pr,sr,Lookup.and_join(b0,Bool.and(b1,Bool.and(b2,Bool.and(b3,Bool.and(b4,Bool.and(b5,Bool.and(b6,Bool.and(b7,Bool.and(b8,Bool.and(b9,Bool.and(b10,Bool.and(b11,b12))))))))))),ok0,j1)})))

# EffectiveCore.Supported: guarded S-fragment (5 clauses) as pure copyable Data.
def zero_zero_range() -> Builtin.Range:
  Builtin.Range{0n,Builtin.Finite{0n}}

def range_lower(r: Builtin.Range) -> Nat:
  match r:
    case Builtin.Range{lo,hi}: lo

def sup_origin_at(+n: Nat, +m: Core<n>, +d: Index.At(n)) -> Bool:
  Bool.or(DecideWF.is_synth_root(row_origin(n,m,d)),DecideWF.is_user_origin(row_origin(n,m,d)))

def sup_no_child_vec(+k: Nat, +n: Nat, +m: Core<n>, +d: Index.At(n),
    +cs: Finite.Vec(Index.At(n),k)) -> Finite.Vec(Bool,k):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match cs:
        case Finite.Cell{c,rest}:
          Finite.Cell{Bool.not(opt_idx_eq(n,row_parent(n,m,c),Some{d})),sup_no_child_vec(p,n,m,d,rest)}

def get_sup_no_child_vec(+k: Nat, +n: Nat, +m: Core<n>, +d: Index.At(n),
    +cs: Finite.Vec(Index.At(n),k), +i: Index.At(k)) ->
    {Finite.get(Bool,k,sup_no_child_vec(k,n,m,d,cs),i) ==
      Bool.not(opt_idx_eq(n,row_parent(n,m,Finite.get(Index.At(n),k,cs,i)),Some{d})) : Bool}:
  match k:
    case 0n:
      Index.absurd({Finite.get(Bool,0n,sup_no_child_vec(0n,n,m,d,cs),i) ==
        Bool.not(opt_idx_eq(n,row_parent(n,m,Finite.get(Index.At(n),0n,cs,i)),Some{d})) : Bool},i)
    case 1n+p:
      match cs:
        case Finite.Cell{c,rest}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{j}: get_sup_no_child_vec(p,n,m,d,rest,j)

def sup_has_child_vec(+k: Nat, +n: Nat, +m: Core<n>, +d: Index.At(n),
    +cs: Finite.Vec(Index.At(n),k)) -> Finite.Vec(Bool,k):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match cs:
        case Finite.Cell{c,rest}:
          Finite.Cell{opt_idx_eq(n,row_parent(n,m,c),Some{d}),sup_has_child_vec(p,n,m,d,rest)}

def get_sup_has_child_vec(+k: Nat, +n: Nat, +m: Core<n>, +d: Index.At(n),
    +cs: Finite.Vec(Index.At(n),k), +i: Index.At(k)) ->
    {Finite.get(Bool,k,sup_has_child_vec(k,n,m,d,cs),i) ==
      opt_idx_eq(n,row_parent(n,m,Finite.get(Index.At(n),k,cs,i)),Some{d}) : Bool}:
  match k:
    case 0n:
      Index.absurd({Finite.get(Bool,0n,sup_has_child_vec(0n,n,m,d,cs),i) ==
        opt_idx_eq(n,row_parent(n,m,Finite.get(Index.At(n),0n,cs,i)),Some{d}) : Bool},i)
    case 1n+p:
      match cs:
        case Finite.Cell{c,rest}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{j}: get_sup_has_child_vec(p,n,m,d,rest,j)

def sup_no_concrete_desc_vec(+k: Nat, +n: Nat, +m: Core<n>, +d: Index.At(n),
    +cs: Finite.Vec(Index.At(n),k)) -> Finite.Vec(Bool,k):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match cs:
        case Finite.Cell{c,rest}:
          Finite.Cell{DecideWF.imp_bool(Bool.not(row_abstract(n,m,c)),Bool.not(decide_super_plus(n,m,c,d))),
            sup_no_concrete_desc_vec(p,n,m,d,rest)}

def get_sup_no_concrete_desc_vec(+k: Nat, +n: Nat, +m: Core<n>, +d: Index.At(n),
    +cs: Finite.Vec(Index.At(n),k), +i: Index.At(k)) ->
    {Finite.get(Bool,k,sup_no_concrete_desc_vec(k,n,m,d,cs),i) ==
      DecideWF.imp_bool(Bool.not(row_abstract(n,m,Finite.get(Index.At(n),k,cs,i))),
        Bool.not(decide_super_plus(n,m,Finite.get(Index.At(n),k,cs,i),d))) : Bool}:
  match k:
    case 0n:
      Index.absurd({Finite.get(Bool,0n,sup_no_concrete_desc_vec(0n,n,m,d,cs),i) ==
        DecideWF.imp_bool(Bool.not(row_abstract(n,m,Finite.get(Index.At(n),0n,cs,i))),
          Bool.not(decide_super_plus(n,m,Finite.get(Index.At(n),0n,cs,i),d))) : Bool},i)
    case 1n+p:
      match cs:
        case Finite.Cell{c,rest}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{j}: get_sup_no_concrete_desc_vec(p,n,m,d,rest,j)

def sup_abs_body_bool(+n: Nat, +m: Core<n>, +d: Index.At(n)) -> Bool:
  +ivs: Finite.Vec(Index.At(n),n) = indices_vec(n)
  Bool.and(is_none_idx(n,row_parent(n,m,d)),
    Bool.and(ref_is_basic(n,row_ref(n,m,d)),
      Bool.and(vec_all_true(n,sup_no_child_vec(n,n,m,d,ivs)),
        Bool.and(DecideWF.range_eq(group_at(n,m,d),Defaults.unrestricted()),
          Bool.or(DecideWF.range_eq(row_mult(n,m,d),Defaults.unrestricted()),
            Bool.and(DecideWF.range_eq(row_mult(n,m,d),zero_zero_range()),
              vec_all_true(n,sup_no_concrete_desc_vec(n,n,m,d,ivs))))))))

def sup_abs_at(+n: Nat, +m: Core<n>, +d: Index.At(n)) -> Bool:
  DecideWF.imp_bool(row_abstract(n,m,d),sup_abs_body_bool(n,m,d))

def sup_super_opt(+n: Nat, +m: Core<n>, +d: Index.At(n), sup: Maybe<&2,Index.At(n)>) -> Bool:
  match sup:
    case None{}: True{}
    case Some{s}: Bool.and(row_abstract(n,m,s),ref_is_basic(n,row_ref(n,m,d)))

def sup_super_at(+n: Nat, +m: Core<n>, +d: Index.At(n)) -> Bool:
  sup_super_opt(n,m,d,row_super(n,m,d))

def sup_target_opt(+n: Nat, +m: Core<n>, tgt: Maybe<&2,Index.At(n)>) -> Bool:
  match tgt:
    case None{}: True{}
    case Some{t}: DecideWF.is_user_origin(row_origin(n,m,t))

def sup_target_at(+n: Nat, +m: Core<n>, +d: Index.At(n)) -> Bool:
  sup_target_opt(n,m,row_target(n,m,d))

def sup_group_at(+n: Nat, +m: Core<n>, +d: Index.At(n)) -> Bool:
  DecideWF.imp_bool(DecideWF.is_le_nat(1n,range_lower(group_at(n,m,d))),
    vec_any_true(n,sup_has_child_vec(n,n,m,d,indices_vec(n))))

def sup_clause_at(+tag: Nat, +n: Nat, +m: Core<n>, +d: Index.At(n)) -> Bool:
  match tag:
    case 0n: sup_origin_at(n,m,d)
    case 1n: sup_abs_at(n,m,d)
    case 2n: sup_super_at(n,m,d)
    case 3n: sup_target_at(n,m,d)
    case 4n+rest: sup_group_at(n,m,d)

def sup_clause_vec(+tag: Nat, +k: Nat, +n: Nat, +m: Core<n>,
    +ds: Finite.Vec(Index.At(n),k)) -> Finite.Vec(Bool,k):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match ds:
        case Finite.Cell{d,rest}:
          Finite.Cell{sup_clause_at(tag,n,m,d),sup_clause_vec(tag,p,n,m,rest)}

def get_sup_clause_vec(+tag: Nat, +k: Nat, +n: Nat, +m: Core<n>,
    +ds: Finite.Vec(Index.At(n),k), +i: Index.At(k)) ->
    {Finite.get(Bool,k,sup_clause_vec(tag,k,n,m,ds),i) ==
      sup_clause_at(tag,n,m,Finite.get(Index.At(n),k,ds,i)) : Bool}:
  match k:
    case 0n:
      Index.absurd({Finite.get(Bool,0n,sup_clause_vec(tag,0n,n,m,ds),i) ==
        sup_clause_at(tag,n,m,Finite.get(Index.At(n),0n,ds,i)) : Bool},i)
    case 1n+p:
      match ds:
        case Finite.Cell{d,rest}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{j}: get_sup_clause_vec(tag,p,n,m,rest,j)

def sup_tag_all_bool(+tag: Nat, +n: Nat, +m: Core<n>) -> Bool:
  vec_all_true(n,sup_clause_vec(tag,n,n,m,indices_vec(n)))

def sup_tag_at(+tag: Nat, +n: Nat, +m: Core<n>,
    +hok: {sup_tag_all_bool(tag,n,m) == True{} : Bool}, +d: Index.At(n)) ->
    {sup_clause_at(tag,n,m,d) == True{} : Bool}:
  +ivs: Finite.Vec(Index.At(n),n) = indices_vec(n)
  +hget: {sup_clause_at(tag,n,m,Finite.get(Index.At(n),n,ivs,d)) == True{} : Bool} =
    Equal.trans(Bool,sup_clause_at(tag,n,m,Finite.get(Index.At(n),n,ivs,d)),
      Finite.get(Bool,n,sup_clause_vec(tag,n,n,m,ivs),d),True{},
      Equal.sym(Bool,Finite.get(Bool,n,sup_clause_vec(tag,n,n,m,ivs),d),
        sup_clause_at(tag,n,m,Finite.get(Index.At(n),n,ivs,d)),
        get_sup_clause_vec(tag,n,n,m,ivs,d)),
      vec_all_at(n,sup_clause_vec(tag,n,n,m,ivs),hok,d))
  Equal.trans(Bool,sup_clause_at(tag,n,m,d),sup_clause_at(tag,n,m,Finite.get(Index.At(n),n,ivs,d)),True{},
    Equal.cong(Index.At(n),Bool,x => sup_clause_at(tag,n,m,x),d,Finite.get(Index.At(n),n,ivs,d),
      Equal.sym(Index.At(n),Finite.get(Index.At(n),n,ivs,d),d,get_indices_vec(n,d))),
    hget)

def check_core_supported(+n: Nat, +m: Core<n>) -> Bool:
  Bool.and(sup_tag_all_bool(0n,n,m),
    Bool.and(sup_tag_all_bool(1n,n,m),
      Bool.and(sup_tag_all_bool(2n,n,m),
        Bool.and(sup_tag_all_bool(3n,n,m),sup_tag_all_bool(4n,n,m)))))

# [impl->req~clafer-effective-core~1]
type Supported<-n: Nat, -m: Core<n>> is Data:
  Supported{
    +ok: {check_core_supported(n,m) == True{} : Bool}
  }

def sup_ok(-n: Nat, -m: Core<n>, +sup: Supported<n,m>) -> {check_core_supported(n,m) == True{} : Bool}:
  match sup:
    case Supported{ok}: ok

def is_user_origin_sound(+o: Syntax.Origin, h: {DecideWF.is_user_origin(o) == True{} : Bool}) ->
    {o == Syntax.User{} : Syntax.Origin}:
  match o:
    case Syntax.SyntheticRoot{}: Index.absurd({Syntax.SyntheticRoot{} == Syntax.User{} : Syntax.Origin},Logic.false_true(h))
    case Syntax.Primitive{d}: Index.absurd({Syntax.Primitive{d} == Syntax.User{} : Syntax.Origin},Logic.false_true(h))
    case Syntax.User{}: {==}

def or_split(+a: Bool, +b: Bool, h: {Bool.or(a,b) == True{} : Bool}) ->
    Either<&2,&2,{a == True{} : Bool},{b == True{} : Bool}>:
  match a:
    case True{}: Inl{{==}}
    case False{}: Inr{h}

def supported_origin_use(+n: Nat, +m: Core<n>, +d: Index.At(n),
    sp_or: Either<&2,&2,{DecideWF.is_synth_root(row_origin(n,m,d)) == True{} : Bool},
      {DecideWF.is_user_origin(row_origin(n,m,d)) == True{} : Bool}>) ->
    Either<&2,&2,{row_origin(n,m,d) == Syntax.SyntheticRoot{} : Syntax.Origin},
      {row_origin(n,m,d) == Syntax.User{} : Syntax.Origin}>:
  match sp_or:
    case Inl{hr}: Inl{DecideWF.is_synth_root_sound(row_origin(n,m,d),hr)}
    case Inr{hu}: Inr{is_user_origin_sound(row_origin(n,m,d),hu)}

def supported_origin(+n: Nat, +m: Core<n>, +sup: Supported<n,m>, +d: Index.At(n)) ->
    Either<&2,&2,{row_origin(n,m,d) == Syntax.SyntheticRoot{} : Syntax.Origin},
      {row_origin(n,m,d) == Syntax.User{} : Syntax.Origin}>:
  +t1: Bool = Bool.and(sup_tag_all_bool(1n,n,m),Bool.and(sup_tag_all_bool(2n,n,m),Bool.and(sup_tag_all_bool(3n,n,m),sup_tag_all_bool(4n,n,m))))
  +h0: {sup_tag_all_bool(0n,n,m) == True{} : Bool} = Lookup.and_left(sup_tag_all_bool(0n,n,m),t1,sup_ok(n,m,sup))
  supported_origin_use(n,m,d,
    or_split(DecideWF.is_synth_root(row_origin(n,m,d)),DecideWF.is_user_origin(row_origin(n,m,d)),sup_tag_at(0n,n,m,h0,d)))

def supported_abstract_parent_none(+n: Nat, +m: Core<n>, +sup: Supported<n,m>, +d: Index.At(n),
    habs: {row_abstract(n,m,d) == True{} : Bool}) ->
    {row_parent(n,m,d) == None{} : Maybe<&2,Index.At(n)>}:
  +s0: Bool = sup_tag_all_bool(0n,n,m)
  +s1: Bool = sup_tag_all_bool(1n,n,m)
  +rest1: Bool = Bool.and(sup_tag_all_bool(2n,n,m),Bool.and(sup_tag_all_bool(3n,n,m),sup_tag_all_bool(4n,n,m)))
  +h1: {s1 == True{} : Bool} = Lookup.and_left(s1,rest1,Lookup.and_right(s0,Bool.and(s1,rest1),sup_ok(n,m,sup)))
  +hbody: {sup_abs_body_bool(n,m,d) == True{} : Bool} =
    DecideWF.imp_sound(row_abstract(n,m,d),sup_abs_body_bool(n,m,d),sup_tag_at(1n,n,m,h1,d),habs)
  +ivs: Finite.Vec(Index.At(n),n) = indices_vec(n)
  +bt: Bool = Bool.and(ref_is_basic(n,row_ref(n,m,d)),Bool.and(vec_all_true(n,sup_no_child_vec(n,n,m,d,ivs)),Bool.and(DecideWF.range_eq(group_at(n,m,d),Defaults.unrestricted()),Bool.or(DecideWF.range_eq(row_mult(n,m,d),Defaults.unrestricted()),Bool.and(DecideWF.range_eq(row_mult(n,m,d),zero_zero_range()),vec_all_true(n,sup_no_concrete_desc_vec(n,n,m,d,ivs)))))))
  is_none_idx_sound(n,row_parent(n,m,d),Lookup.and_left(is_none_idx(n,row_parent(n,m,d)),bt,hbody))

def supported_abstract_ref_basic(+n: Nat, +m: Core<n>, +sup: Supported<n,m>, +d: Index.At(n),
    habs: {row_abstract(n,m,d) == True{} : Bool}) ->
    {row_ref(n,m,d) == FamilyRef.Basic{} : FamilyRef.Reference<Index.At(n)>}:
  +s0: Bool = sup_tag_all_bool(0n,n,m)
  +s1: Bool = sup_tag_all_bool(1n,n,m)
  +rest1: Bool = Bool.and(sup_tag_all_bool(2n,n,m),Bool.and(sup_tag_all_bool(3n,n,m),sup_tag_all_bool(4n,n,m)))
  +h1: {s1 == True{} : Bool} = Lookup.and_left(s1,rest1,Lookup.and_right(s0,Bool.and(s1,rest1),sup_ok(n,m,sup)))
  +hbody: {sup_abs_body_bool(n,m,d) == True{} : Bool} =
    DecideWF.imp_sound(row_abstract(n,m,d),sup_abs_body_bool(n,m,d),sup_tag_at(1n,n,m,h1,d),habs)
  +ivs: Finite.Vec(Index.At(n),n) = indices_vec(n)
  +bt2: Bool = Bool.and(vec_all_true(n,sup_no_child_vec(n,n,m,d,ivs)),Bool.and(DecideWF.range_eq(group_at(n,m,d),Defaults.unrestricted()),Bool.or(DecideWF.range_eq(row_mult(n,m,d),Defaults.unrestricted()),Bool.and(DecideWF.range_eq(row_mult(n,m,d),zero_zero_range()),vec_all_true(n,sup_no_concrete_desc_vec(n,n,m,d,ivs))))))
  +bt1: Bool = Bool.and(ref_is_basic(n,row_ref(n,m,d)),bt2)
  ref_is_basic_sound(n,row_ref(n,m,d),
    Lookup.and_left(ref_is_basic(n,row_ref(n,m,d)),bt2,Lookup.and_right(is_none_idx(n,row_parent(n,m,d)),bt1,hbody)))

def supported_abstract_no_child(+n: Nat, +m: Core<n>, +sup: Supported<n,m>,
    +d: Index.At(n), habs: {row_abstract(n,m,d) == True{} : Bool},
    +c: Index.At(n), hpar: {row_parent(n,m,c) == Some{d} : Maybe<&2,Index.At(n)>}) -> Empty:
  +s0: Bool = sup_tag_all_bool(0n,n,m)
  +s1: Bool = sup_tag_all_bool(1n,n,m)
  +rest1: Bool = Bool.and(sup_tag_all_bool(2n,n,m),Bool.and(sup_tag_all_bool(3n,n,m),sup_tag_all_bool(4n,n,m)))
  +h1: {s1 == True{} : Bool} = Lookup.and_left(s1,rest1,Lookup.and_right(s0,Bool.and(s1,rest1),sup_ok(n,m,sup)))
  +hbody: {sup_abs_body_bool(n,m,d) == True{} : Bool} =
    DecideWF.imp_sound(row_abstract(n,m,d),sup_abs_body_bool(n,m,d),sup_tag_at(1n,n,m,h1,d),habs)
  +ivs: Finite.Vec(Index.At(n),n) = indices_vec(n)
  +bt3: Bool = Bool.and(DecideWF.range_eq(group_at(n,m,d),Defaults.unrestricted()),Bool.or(DecideWF.range_eq(row_mult(n,m,d),Defaults.unrestricted()),Bool.and(DecideWF.range_eq(row_mult(n,m,d),zero_zero_range()),vec_all_true(n,sup_no_concrete_desc_vec(n,n,m,d,ivs)))))
  +bt2: Bool = Bool.and(vec_all_true(n,sup_no_child_vec(n,n,m,d,ivs)),bt3)
  +bt1: Bool = Bool.and(ref_is_basic(n,row_ref(n,m,d)),bt2)
  +hno: {vec_all_true(n,sup_no_child_vec(n,n,m,d,ivs)) == True{} : Bool} =
    Lookup.and_left(vec_all_true(n,sup_no_child_vec(n,n,m,d,ivs)),bt3,
      Lookup.and_right(ref_is_basic(n,row_ref(n,m,d)),bt2,
        Lookup.and_right(is_none_idx(n,row_parent(n,m,d)),bt1,hbody)))
  +hget: {Bool.not(opt_idx_eq(n,row_parent(n,m,Finite.get(Index.At(n),n,ivs,c)),Some{d})) == True{} : Bool} =
    Equal.trans(Bool,
      Bool.not(opt_idx_eq(n,row_parent(n,m,Finite.get(Index.At(n),n,ivs,c)),Some{d})),
      Finite.get(Bool,n,sup_no_child_vec(n,n,m,d,ivs),c),
      True{},
      Equal.sym(Bool,Finite.get(Bool,n,sup_no_child_vec(n,n,m,d,ivs),c),
        Bool.not(opt_idx_eq(n,row_parent(n,m,Finite.get(Index.At(n),n,ivs,c)),Some{d})),
        get_sup_no_child_vec(n,n,m,d,ivs,c)),
      vec_all_at(n,sup_no_child_vec(n,n,m,d,ivs),hno,c))
  +hc: {Bool.not(opt_idx_eq(n,row_parent(n,m,c),Some{d})) == True{} : Bool} =
    Equal.trans(Bool,Bool.not(opt_idx_eq(n,row_parent(n,m,c),Some{d})),
      Bool.not(opt_idx_eq(n,row_parent(n,m,Finite.get(Index.At(n),n,ivs,c)),Some{d})),True{},
      Equal.cong(Index.At(n),Bool,x => Bool.not(opt_idx_eq(n,row_parent(n,m,x),Some{d})),
        c,Finite.get(Index.At(n),n,ivs,c),
        Equal.sym(Index.At(n),Finite.get(Index.At(n),n,ivs,c),c,get_indices_vec(n,c))),
      hget)
  Logic.false_true(Equal.trans(Bool,False{},opt_idx_eq(n,row_parent(n,m,c),Some{d}),True{},
    Equal.sym(Bool,opt_idx_eq(n,row_parent(n,m,c),Some{d}),False{},
      not_true_to_false(opt_idx_eq(n,row_parent(n,m,c),Some{d}),hc)),
    opt_idx_eq_complete(n,row_parent(n,m,c),Some{d},hpar)))

def supported_abstract_group(+n: Nat, +m: Core<n>, +sup: Supported<n,m>, +d: Index.At(n),
    habs: {row_abstract(n,m,d) == True{} : Bool}) ->
    {group_at(n,m,d) == Defaults.unrestricted() : Builtin.Range}:
  +s0: Bool = sup_tag_all_bool(0n,n,m)
  +s1: Bool = sup_tag_all_bool(1n,n,m)
  +rest1: Bool = Bool.and(sup_tag_all_bool(2n,n,m),Bool.and(sup_tag_all_bool(3n,n,m),sup_tag_all_bool(4n,n,m)))
  +h1: {s1 == True{} : Bool} = Lookup.and_left(s1,rest1,Lookup.and_right(s0,Bool.and(s1,rest1),sup_ok(n,m,sup)))
  +hbody: {sup_abs_body_bool(n,m,d) == True{} : Bool} =
    DecideWF.imp_sound(row_abstract(n,m,d),sup_abs_body_bool(n,m,d),sup_tag_at(1n,n,m,h1,d),habs)
  +ivs: Finite.Vec(Index.At(n),n) = indices_vec(n)
  +bt4: Bool = Bool.or(DecideWF.range_eq(row_mult(n,m,d),Defaults.unrestricted()),Bool.and(DecideWF.range_eq(row_mult(n,m,d),zero_zero_range()),vec_all_true(n,sup_no_concrete_desc_vec(n,n,m,d,ivs))))
  +bt3: Bool = Bool.and(DecideWF.range_eq(group_at(n,m,d),Defaults.unrestricted()),bt4)
  +bt2: Bool = Bool.and(vec_all_true(n,sup_no_child_vec(n,n,m,d,ivs)),bt3)
  +bt1: Bool = Bool.and(ref_is_basic(n,row_ref(n,m,d)),bt2)
  DecideWF.range_eq_sound(group_at(n,m,d),Defaults.unrestricted(),
    Lookup.and_left(DecideWF.range_eq(group_at(n,m,d),Defaults.unrestricted()),bt4,
      Lookup.and_right(vec_all_true(n,sup_no_child_vec(n,n,m,d,ivs)),bt3,
        Lookup.and_right(ref_is_basic(n,row_ref(n,m,d)),bt2,
          Lookup.and_right(is_none_idx(n,row_parent(n,m,d)),bt1,hbody)))))

def supported_abstract_mult_use(+n: Nat, +m: Core<n>, +d: Index.At(n),
    sp_mult: Either<&2,&2,{DecideWF.range_eq(row_mult(n,m,d),Defaults.unrestricted()) == True{} : Bool},
      {Bool.and(DecideWF.range_eq(row_mult(n,m,d),zero_zero_range()),
         vec_all_true(n,sup_no_concrete_desc_vec(n,n,m,d,indices_vec(n)))) == True{} : Bool}>) ->
    Either<&1,&1,{row_mult(n,m,d) == Defaults.unrestricted() : Builtin.Range},
      {row_mult(n,m,d) == zero_zero_range() : Builtin.Range} &
      (@+c: Index.At(n) -> {row_abstract(n,m,c) == False{} : Bool} -> SuperPlus<n,m,c,d> -> Empty)>:
  match sp_mult:
    case Inl{hunr}: Inl{DecideWF.range_eq_sound(row_mult(n,m,d),Defaults.unrestricted(),hunr)}
    case Inr{hz}:
      +ivs: Finite.Vec(Index.At(n),n) = indices_vec(n)
      +hz: {Bool.and(DecideWF.range_eq(row_mult(n,m,d),zero_zero_range()),vec_all_true(n,sup_no_concrete_desc_vec(n,n,m,d,ivs))) == True{} : Bool} = hz
      +hno: {vec_all_true(n,sup_no_concrete_desc_vec(n,n,m,d,ivs)) == True{} : Bool} =
        Lookup.and_right(DecideWF.range_eq(row_mult(n,m,d),zero_zero_range()),
          vec_all_true(n,sup_no_concrete_desc_vec(n,n,m,d,ivs)),hz)
      Inr{(DecideWF.range_eq_sound(row_mult(n,m,d),zero_zero_range(),
            Lookup.and_left(DecideWF.range_eq(row_mult(n,m,d),zero_zero_range()),
              vec_all_true(n,sup_no_concrete_desc_vec(n,n,m,d,ivs)),hz)),
          c => hconc => hsp => (
            +hget: {DecideWF.imp_bool(Bool.not(row_abstract(n,m,Finite.get(Index.At(n),n,ivs,c))),
              Bool.not(decide_super_plus(n,m,Finite.get(Index.At(n),n,ivs,c),d))) == True{} : Bool} =
              Equal.trans(Bool,
                DecideWF.imp_bool(Bool.not(row_abstract(n,m,Finite.get(Index.At(n),n,ivs,c))),
                  Bool.not(decide_super_plus(n,m,Finite.get(Index.At(n),n,ivs,c),d))),
                Finite.get(Bool,n,sup_no_concrete_desc_vec(n,n,m,d,ivs),c),True{},
                Equal.sym(Bool,Finite.get(Bool,n,sup_no_concrete_desc_vec(n,n,m,d,ivs),c),
                  DecideWF.imp_bool(Bool.not(row_abstract(n,m,Finite.get(Index.At(n),n,ivs,c))),
                    Bool.not(decide_super_plus(n,m,Finite.get(Index.At(n),n,ivs,c),d))),
                  get_sup_no_concrete_desc_vec(n,n,m,d,ivs,c)),
                vec_all_at(n,sup_no_concrete_desc_vec(n,n,m,d,ivs),hno,c))
            +hc: {DecideWF.imp_bool(Bool.not(row_abstract(n,m,c)),Bool.not(decide_super_plus(n,m,c,d))) == True{} : Bool} =
              Equal.trans(Bool,
                DecideWF.imp_bool(Bool.not(row_abstract(n,m,c)),Bool.not(decide_super_plus(n,m,c,d))),
                DecideWF.imp_bool(Bool.not(row_abstract(n,m,Finite.get(Index.At(n),n,ivs,c))),
                  Bool.not(decide_super_plus(n,m,Finite.get(Index.At(n),n,ivs,c),d))),True{},
                Equal.cong(Index.At(n),Bool,x => DecideWF.imp_bool(Bool.not(row_abstract(n,m,x)),Bool.not(decide_super_plus(n,m,x,d))),
                  c,Finite.get(Index.At(n),n,ivs,c),
                  Equal.sym(Index.At(n),Finite.get(Index.At(n),n,ivs,c),c,get_indices_vec(n,c))),
                hget)
            +hnot_sp: {Bool.not(decide_super_plus(n,m,c,d)) == True{} : Bool} =
              DecideWF.imp_sound(Bool.not(row_abstract(n,m,c)),Bool.not(decide_super_plus(n,m,c,d)),hc,
                Equal.cong(Bool,Bool,Bool.not,row_abstract(n,m,c),False{},hconc))
            Logic.false_true(Equal.trans(Bool,False{},decide_super_plus(n,m,c,d),True{},
              Equal.sym(Bool,decide_super_plus(n,m,c,d),False{},
                not_true_to_false(decide_super_plus(n,m,c,d),hnot_sp)),
              super_plus_decide_complete(n,m,c,d,hsp)))
          ))}

def supported_abstract_mult(+n: Nat, +m: Core<n>, +sup: Supported<n,m>, +d: Index.At(n),
    habs: {row_abstract(n,m,d) == True{} : Bool}) ->
    Either<&1,&1,{row_mult(n,m,d) == Defaults.unrestricted() : Builtin.Range},
      {row_mult(n,m,d) == zero_zero_range() : Builtin.Range} &
      (@+c: Index.At(n) -> {row_abstract(n,m,c) == False{} : Bool} -> SuperPlus<n,m,c,d> -> Empty)>:
  +s0: Bool = sup_tag_all_bool(0n,n,m)
  +s1: Bool = sup_tag_all_bool(1n,n,m)
  +rest1: Bool = Bool.and(sup_tag_all_bool(2n,n,m),Bool.and(sup_tag_all_bool(3n,n,m),sup_tag_all_bool(4n,n,m)))
  +h1: {s1 == True{} : Bool} = Lookup.and_left(s1,rest1,Lookup.and_right(s0,Bool.and(s1,rest1),sup_ok(n,m,sup)))
  +hbody: {sup_abs_body_bool(n,m,d) == True{} : Bool} =
    DecideWF.imp_sound(row_abstract(n,m,d),sup_abs_body_bool(n,m,d),sup_tag_at(1n,n,m,h1,d),habs)
  +ivs: Finite.Vec(Index.At(n),n) = indices_vec(n)
  +zpart: Bool = Bool.and(DecideWF.range_eq(row_mult(n,m,d),zero_zero_range()),vec_all_true(n,sup_no_concrete_desc_vec(n,n,m,d,ivs)))
  +bt4: Bool = Bool.or(DecideWF.range_eq(row_mult(n,m,d),Defaults.unrestricted()),zpart)
  +bt3: Bool = Bool.and(DecideWF.range_eq(group_at(n,m,d),Defaults.unrestricted()),bt4)
  +bt2: Bool = Bool.and(vec_all_true(n,sup_no_child_vec(n,n,m,d,ivs)),bt3)
  +bt1: Bool = Bool.and(ref_is_basic(n,row_ref(n,m,d)),bt2)
  +hor: {bt4 == True{} : Bool} =
    Lookup.and_right(DecideWF.range_eq(group_at(n,m,d),Defaults.unrestricted()),bt4,
      Lookup.and_right(vec_all_true(n,sup_no_child_vec(n,n,m,d,ivs)),bt3,
        Lookup.and_right(ref_is_basic(n,row_ref(n,m,d)),bt2,
          Lookup.and_right(is_none_idx(n,row_parent(n,m,d)),bt1,hbody))))
  supported_abstract_mult_use(n,m,d,or_split(DecideWF.range_eq(row_mult(n,m,d),Defaults.unrestricted()),zpart,hor))

def supported_super(+n: Nat, +m: Core<n>, +sup: Supported<n,m>,
    +d: Index.At(n), +s: Index.At(n),
    hs: {row_super(n,m,d) == Some{s} : Maybe<&2,Index.At(n)>}) ->
    {row_abstract(n,m,s) == True{} : Bool} &
    {row_ref(n,m,d) == FamilyRef.Basic{} : FamilyRef.Reference<Index.At(n)>}:
  +s0: Bool = sup_tag_all_bool(0n,n,m)
  +s1: Bool = sup_tag_all_bool(1n,n,m)
  +s2: Bool = sup_tag_all_bool(2n,n,m)
  +rest2: Bool = Bool.and(sup_tag_all_bool(3n,n,m),sup_tag_all_bool(4n,n,m))
  +h2: {s2 == True{} : Bool} =
    Lookup.and_left(s2,rest2,Lookup.and_right(s1,Bool.and(s2,rest2),Lookup.and_right(s0,Bool.and(s1,Bool.and(s2,rest2)),sup_ok(n,m,sup))))
  +hpair: {Bool.and(row_abstract(n,m,s),ref_is_basic(n,row_ref(n,m,d))) == True{} : Bool} =
    Equal.trans(Bool,Bool.and(row_abstract(n,m,s),ref_is_basic(n,row_ref(n,m,d))),sup_super_at(n,m,d),True{},
      Equal.cong(Maybe<&2,Index.At(n)>,Bool,o => sup_super_opt(n,m,d,o),Some{s},row_super(n,m,d),
        Equal.sym(Maybe<&2,Index.At(n)>,row_super(n,m,d),Some{s},hs)),
      sup_tag_at(2n,n,m,h2,d))
  (Lookup.and_left(row_abstract(n,m,s),ref_is_basic(n,row_ref(n,m,d)),hpair),
   ref_is_basic_sound(n,row_ref(n,m,d),Lookup.and_right(row_abstract(n,m,s),ref_is_basic(n,row_ref(n,m,d)),hpair)))

def supported_target(+n: Nat, +m: Core<n>, +sup: Supported<n,m>,
    +d: Index.At(n), +t: Index.At(n),
    ht: {row_target(n,m,d) == Some{t} : Maybe<&2,Index.At(n)>}) ->
    {row_origin(n,m,t) == Syntax.User{} : Syntax.Origin}:
  +s0: Bool = sup_tag_all_bool(0n,n,m)
  +s1: Bool = sup_tag_all_bool(1n,n,m)
  +s2: Bool = sup_tag_all_bool(2n,n,m)
  +s3: Bool = sup_tag_all_bool(3n,n,m)
  +s4: Bool = sup_tag_all_bool(4n,n,m)
  +h3: {s3 == True{} : Bool} =
    Lookup.and_left(s3,s4,Lookup.and_right(s2,Bool.and(s3,s4),Lookup.and_right(s1,Bool.and(s2,Bool.and(s3,s4)),
      Lookup.and_right(s0,Bool.and(s1,Bool.and(s2,Bool.and(s3,s4))),sup_ok(n,m,sup)))))
  +hu: {DecideWF.is_user_origin(row_origin(n,m,t)) == True{} : Bool} =
    Equal.trans(Bool,DecideWF.is_user_origin(row_origin(n,m,t)),sup_target_at(n,m,d),True{},
      Equal.cong(Maybe<&2,Index.At(n)>,Bool,o => sup_target_opt(n,m,o),Some{t},row_target(n,m,d),
        Equal.sym(Maybe<&2,Index.At(n)>,row_target(n,m,d),Some{t},ht)),
      sup_tag_at(3n,n,m,h3,d))
  is_user_origin_sound(row_origin(n,m,t),hu)

def supported_group_use(+n: Nat, +m: Core<n>, +d: Index.At(n),
    gwit: VecGood<n,sup_has_child_vec(n,n,m,d,indices_vec(n))>) ->
    (&c: Index.At(n) -> {row_parent(n,m,c) == Some{d} : Maybe<&2,Index.At(n)>}):
  match gwit:
    case VecGood{i,hi}:
      +ivs: Finite.Vec(Index.At(n),n) = indices_vec(n)
      +i: Index.At(n) = i
      +c: Index.At(n) = Finite.get(Index.At(n),n,ivs,i)
      +hc: {opt_idx_eq(n,row_parent(n,m,c),Some{d}) == True{} : Bool} =
        Equal.trans(Bool,opt_idx_eq(n,row_parent(n,m,c),Some{d}),
          Finite.get(Bool,n,sup_has_child_vec(n,n,m,d,ivs),i),True{},
          Equal.sym(Bool,Finite.get(Bool,n,sup_has_child_vec(n,n,m,d,ivs),i),
            opt_idx_eq(n,row_parent(n,m,c),Some{d}),
            get_sup_has_child_vec(n,n,m,d,ivs,i)),
          hi)
      (c,opt_idx_eq_sound(n,row_parent(n,m,c),Some{d},hc))

def supported_group(+n: Nat, +m: Core<n>, +sup: Supported<n,m>,
    +d: Index.At(n), hpos: Order.LE(1n,range_lower(group_at(n,m,d)))) ->
    (&c: Index.At(n) -> {row_parent(n,m,c) == Some{d} : Maybe<&2,Index.At(n)>}):
  +s0: Bool = sup_tag_all_bool(0n,n,m)
  +s1: Bool = sup_tag_all_bool(1n,n,m)
  +s2: Bool = sup_tag_all_bool(2n,n,m)
  +s3: Bool = sup_tag_all_bool(3n,n,m)
  +s4: Bool = sup_tag_all_bool(4n,n,m)
  +h4: {s4 == True{} : Bool} =
    Lookup.and_right(s3,s4,Lookup.and_right(s2,Bool.and(s3,s4),Lookup.and_right(s1,Bool.and(s2,Bool.and(s3,s4)),
      Lookup.and_right(s0,Bool.and(s1,Bool.and(s2,Bool.and(s3,s4))),sup_ok(n,m,sup)))))
  +ivs: Finite.Vec(Index.At(n),n) = indices_vec(n)
  +hany: {vec_any_true(n,sup_has_child_vec(n,n,m,d,ivs)) == True{} : Bool} =
    DecideWF.imp_sound(DecideWF.is_le_nat(1n,range_lower(group_at(n,m,d))),
      vec_any_true(n,sup_has_child_vec(n,n,m,d,ivs)),
      sup_tag_at(4n,n,m,h4,d),
      le_to_bool(1n,range_lower(group_at(n,m,d)),hpos))
  supported_group_use(n,m,d,vec_any_witness(n,sup_has_child_vec(n,n,m,d,ivs),hany))

def range_eq_refl(+r: Builtin.Range) -> {DecideWF.range_eq(r,r) == True{} : Bool}:
  match r:
    case Builtin.Range{lo,hi}:
      match hi:
        case Builtin.Finite{u}: Lookup.and_join(Nat.is_eq(lo,lo),Nat.is_eq(u,u),Facts.eq_refl(lo),Facts.eq_refl(u))
        case Builtin.Unbounded{}: Lookup.and_join(Nat.is_eq(lo,lo),True{},Facts.eq_refl(lo),{==})

def range_eq_complete(+a: Builtin.Range, -b: Builtin.Range, same: {a == b : Builtin.Range}) ->
    {DecideWF.range_eq(a,b) == True{} : Bool}:
  %same : {DecideWF.range_eq(a,_) == True{} : Bool}
  range_eq_refl(a)

def certify_sup_origin_use(+n: Nat, +m: Core<n>, +d: Index.At(n),
    orig_d: Either<&2,&2,{row_origin(n,m,d) == Syntax.SyntheticRoot{} : Syntax.Origin},
      {row_origin(n,m,d) == Syntax.User{} : Syntax.Origin}>) ->
    {sup_origin_at(n,m,d) == True{} : Bool}:
  match orig_d:
    case Inl{hr}:
      or_left_true(DecideWF.is_synth_root(row_origin(n,m,d)),DecideWF.is_user_origin(row_origin(n,m,d)),
        Equal.cong(Syntax.Origin,Bool,DecideWF.is_synth_root,row_origin(n,m,d),Syntax.SyntheticRoot{},hr))
    case Inr{hu}:
      or_right_true(DecideWF.is_synth_root(row_origin(n,m,d)),DecideWF.is_user_origin(row_origin(n,m,d)),
        Equal.cong(Syntax.Origin,Bool,DecideWF.is_user_origin,row_origin(n,m,d),Syntax.User{},hu))

def ne_true_not_bool_sp(+n: Nat, +m: Core<n>, +c: Index.At(n), +d: Index.At(n),
    +flag: Bool, hflag: {decide_super_plus(n,m,c,d) == flag : Bool},
    refute: SuperPlus<n,m,c,d> -> Empty) ->
    {Bool.not(decide_super_plus(n,m,c,d)) == True{} : Bool}:
  match flag:
    case False{}: Equal.cong(Bool,Bool,Bool.not,decide_super_plus(n,m,c,d),False{},hflag)
    case True{}: Index.absurd({Bool.not(decide_super_plus(n,m,c,d)) == True{} : Bool},refute(super_plus_decide_sound(n,m,c,d,hflag)))

def not_false_to_true(+b: Bool, h: {Bool.not(b) == False{} : Bool}) -> {b == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: Index.absurd({False{} == True{} : Bool},Logic.false_true(Equal.sym(Bool,True{},False{},h)))

def certify_sup_abs_mult_use(+n: Nat, +m: Core<n>, +d: Index.At(n),
    am: Either<&1,&1,{row_mult(n,m,d) == Defaults.unrestricted() : Builtin.Range},
      {row_mult(n,m,d) == zero_zero_range() : Builtin.Range} &
      (@+c: Index.At(n) -> {row_abstract(n,m,c) == False{} : Bool} -> SuperPlus<n,m,c,d> -> Empty)>) ->
    {Bool.or(DecideWF.range_eq(row_mult(n,m,d),Defaults.unrestricted()),
       Bool.and(DecideWF.range_eq(row_mult(n,m,d),zero_zero_range()),
         vec_all_true(n,sup_no_concrete_desc_vec(n,n,m,d,indices_vec(n))))) == True{} : Bool}:
  match am:
    case Inl{hunr}:
      or_left_true(DecideWF.range_eq(row_mult(n,m,d),Defaults.unrestricted()),
        Bool.and(DecideWF.range_eq(row_mult(n,m,d),zero_zero_range()),
          vec_all_true(n,sup_no_concrete_desc_vec(n,n,m,d,indices_vec(n)))),
        range_eq_complete(row_mult(n,m,d),Defaults.unrestricted(),hunr))
    case Inr{(hzero,no_desc)}:
      +ivs: Finite.Vec(Index.At(n),n) = indices_vec(n)
      +hno_ok: {vec_all_true(n,sup_no_concrete_desc_vec(n,n,m,d,ivs)) == True{} : Bool} =
        vec_certify_all(n,sup_no_concrete_desc_vec(n,n,m,d,ivs),i => hbad => (
          +c: Index.At(n) = Finite.get(Index.At(n),n,ivs,i)
          +hfalse: {DecideWF.imp_bool(Bool.not(row_abstract(n,m,c)),Bool.not(decide_super_plus(n,m,c,d))) == False{} : Bool} =
            Equal.trans(Bool,
              DecideWF.imp_bool(Bool.not(row_abstract(n,m,c)),Bool.not(decide_super_plus(n,m,c,d))),
              Finite.get(Bool,n,sup_no_concrete_desc_vec(n,n,m,d,ivs),i),False{},
              Equal.sym(Bool,Finite.get(Bool,n,sup_no_concrete_desc_vec(n,n,m,d,ivs),i),
                DecideWF.imp_bool(Bool.not(row_abstract(n,m,c)),Bool.not(decide_super_plus(n,m,c,d))),
                get_sup_no_concrete_desc_vec(n,n,m,d,ivs,i)),
              hbad)
          imp_refute(Bool.not(row_abstract(n,m,c)),Bool.not(decide_super_plus(n,m,c,d)),hfalse,
            hnot_abs => ne_true_not_bool_sp(n,m,c,d,decide_super_plus(n,m,c,d),{==},
              hsp => no_desc(c,not_true_to_false(row_abstract(n,m,c),hnot_abs),hsp)))
        ))
      or_right_true(DecideWF.range_eq(row_mult(n,m,d),Defaults.unrestricted()),
        Bool.and(DecideWF.range_eq(row_mult(n,m,d),zero_zero_range()),
          vec_all_true(n,sup_no_concrete_desc_vec(n,n,m,d,ivs))),
        Lookup.and_join(DecideWF.range_eq(row_mult(n,m,d),zero_zero_range()),
          vec_all_true(n,sup_no_concrete_desc_vec(n,n,m,d,ivs)),
          range_eq_complete(row_mult(n,m,d),zero_zero_range(),hzero),
          hno_ok))

def certify_sup_abs_use(+n: Nat, +m: Core<n>, +d: Index.At(n),
    tup: {row_parent(n,m,d) == None{} : Maybe<&2,Index.At(n)>} &
      ({row_ref(n,m,d) == FamilyRef.Basic{} : FamilyRef.Reference<Index.At(n)>} &
       ((@+c: Index.At(n) -> {row_parent(n,m,c) == Some{d} : Maybe<&2,Index.At(n)>} -> Empty) &
        ({group_at(n,m,d) == Defaults.unrestricted() : Builtin.Range} &
         Either<&1,&1,{row_mult(n,m,d) == Defaults.unrestricted() : Builtin.Range},
           {row_mult(n,m,d) == zero_zero_range() : Builtin.Range} &
           (@+c: Index.At(n) -> {row_abstract(n,m,c) == False{} : Bool} -> SuperPlus<n,m,c,d> -> Empty)>)))) ->
    {sup_abs_body_bool(n,m,d) == True{} : Bool}:
  match tup:
    case (hp,(hr,(no_ch,(hg,am)))):
      +ivs: Finite.Vec(Index.At(n),n) = indices_vec(n)
      +hno_ch: {vec_all_true(n,sup_no_child_vec(n,n,m,d,ivs)) == True{} : Bool} =
        vec_certify_all(n,sup_no_child_vec(n,n,m,d,ivs),i => hbad => (
          +c: Index.At(n) = Finite.get(Index.At(n),n,ivs,i)
          +hfalse: {Bool.not(opt_idx_eq(n,row_parent(n,m,c),Some{d})) == False{} : Bool} =
            Equal.trans(Bool,Bool.not(opt_idx_eq(n,row_parent(n,m,c),Some{d})),
              Finite.get(Bool,n,sup_no_child_vec(n,n,m,d,ivs),i),False{},
              Equal.sym(Bool,Finite.get(Bool,n,sup_no_child_vec(n,n,m,d,ivs),i),
                Bool.not(opt_idx_eq(n,row_parent(n,m,c),Some{d})),
                get_sup_no_child_vec(n,n,m,d,ivs,i)),
              hbad)
          no_ch(c,opt_idx_eq_sound(n,row_parent(n,m,c),Some{d},
            not_false_to_true(opt_idx_eq(n,row_parent(n,m,c),Some{d}),hfalse)))
        ))
      +hm: {Bool.or(DecideWF.range_eq(row_mult(n,m,d),Defaults.unrestricted()),
        Bool.and(DecideWF.range_eq(row_mult(n,m,d),zero_zero_range()),
          vec_all_true(n,sup_no_concrete_desc_vec(n,n,m,d,ivs)))) == True{} : Bool} =
        certify_sup_abs_mult_use(n,m,d,am)
      Lookup.and_join(is_none_idx(n,row_parent(n,m,d)),
        Bool.and(ref_is_basic(n,row_ref(n,m,d)),
          Bool.and(vec_all_true(n,sup_no_child_vec(n,n,m,d,ivs)),
            Bool.and(DecideWF.range_eq(group_at(n,m,d),Defaults.unrestricted()),
              Bool.or(DecideWF.range_eq(row_mult(n,m,d),Defaults.unrestricted()),
                Bool.and(DecideWF.range_eq(row_mult(n,m,d),zero_zero_range()),
                  vec_all_true(n,sup_no_concrete_desc_vec(n,n,m,d,ivs))))))),
        is_none_idx_complete(n,row_parent(n,m,d),hp),
        Lookup.and_join(ref_is_basic(n,row_ref(n,m,d)),
          Bool.and(vec_all_true(n,sup_no_child_vec(n,n,m,d,ivs)),
            Bool.and(DecideWF.range_eq(group_at(n,m,d),Defaults.unrestricted()),
              Bool.or(DecideWF.range_eq(row_mult(n,m,d),Defaults.unrestricted()),
                Bool.and(DecideWF.range_eq(row_mult(n,m,d),zero_zero_range()),
                  vec_all_true(n,sup_no_concrete_desc_vec(n,n,m,d,ivs)))))),
          ref_is_basic_complete(n,row_ref(n,m,d),hr),
          Lookup.and_join(vec_all_true(n,sup_no_child_vec(n,n,m,d,ivs)),
            Bool.and(DecideWF.range_eq(group_at(n,m,d),Defaults.unrestricted()),
              Bool.or(DecideWF.range_eq(row_mult(n,m,d),Defaults.unrestricted()),
                Bool.and(DecideWF.range_eq(row_mult(n,m,d),zero_zero_range()),
                  vec_all_true(n,sup_no_concrete_desc_vec(n,n,m,d,ivs))))),
            hno_ch,
            Lookup.and_join(DecideWF.range_eq(group_at(n,m,d),Defaults.unrestricted()),
              Bool.or(DecideWF.range_eq(row_mult(n,m,d),Defaults.unrestricted()),
                Bool.and(DecideWF.range_eq(row_mult(n,m,d),zero_zero_range()),
                  vec_all_true(n,sup_no_concrete_desc_vec(n,n,m,d,ivs)))),
              range_eq_complete(group_at(n,m,d),Defaults.unrestricted(),hg),
              hm))))

def certify_sup_super_pair(+n: Nat, +m: Core<n>, +d: Index.At(n), +s: Index.At(n),
    pair: {row_abstract(n,m,s) == True{} : Bool} &
      {row_ref(n,m,d) == FamilyRef.Basic{} : FamilyRef.Reference<Index.At(n)>}) ->
    {Bool.and(row_abstract(n,m,s),ref_is_basic(n,row_ref(n,m,d))) == True{} : Bool}:
  match pair:
    case (ha,hr):
      Lookup.and_join(row_abstract(n,m,s),ref_is_basic(n,row_ref(n,m,d)),ha,ref_is_basic_complete(n,row_ref(n,m,d),hr))

def certify_sup_super_step(+n: Nat, +m: Core<n>, +d: Index.At(n),
    +sup: Maybe<&2,Index.At(n)>, +hsup: {row_super(n,m,d) == sup : Maybe<&2,Index.At(n)>},
    at_s: @+s: Index.At(n) -> {row_super(n,m,d) == Some{s} : Maybe<&2,Index.At(n)>} ->
      ({row_abstract(n,m,s) == True{} : Bool} &
       {row_ref(n,m,d) == FamilyRef.Basic{} : FamilyRef.Reference<Index.At(n)>})) ->
    {sup_super_at(n,m,d) == True{} : Bool}:
  match sup:
    case None{}:
      Equal.cong(Maybe<&2,Index.At(n)>,Bool,o => sup_super_opt(n,m,d,o),row_super(n,m,d),None{},hsup)
    case Some{s}:
      Equal.trans(Bool,sup_super_at(n,m,d),Bool.and(row_abstract(n,m,s),ref_is_basic(n,row_ref(n,m,d))),True{},
        Equal.cong(Maybe<&2,Index.At(n)>,Bool,o => sup_super_opt(n,m,d,o),row_super(n,m,d),Some{s},hsup),
        certify_sup_super_pair(n,m,d,s,at_s(s,hsup)))

def certify_sup_target_step(+n: Nat, +m: Core<n>, +d: Index.At(n),
    +tgt: Maybe<&2,Index.At(n)>, +htgt: {row_target(n,m,d) == tgt : Maybe<&2,Index.At(n)>},
    at_t: @+t: Index.At(n) -> {row_target(n,m,d) == Some{t} : Maybe<&2,Index.At(n)>} ->
      {row_origin(n,m,t) == Syntax.User{} : Syntax.Origin}) ->
    {sup_target_at(n,m,d) == True{} : Bool}:
  match tgt:
    case None{}:
      Equal.cong(Maybe<&2,Index.At(n)>,Bool,o => sup_target_opt(n,m,o),row_target(n,m,d),None{},htgt)
    case Some{t}:
      Equal.trans(Bool,sup_target_at(n,m,d),DecideWF.is_user_origin(row_origin(n,m,t)),True{},
        Equal.cong(Maybe<&2,Index.At(n)>,Bool,o => sup_target_opt(n,m,o),row_target(n,m,d),Some{t},htgt),
        Equal.cong(Syntax.Origin,Bool,DecideWF.is_user_origin,row_origin(n,m,t),Syntax.User{},at_t(t,htgt)))

def certify_sup_group_use(+n: Nat, +m: Core<n>, +d: Index.At(n),
    wit: &c: Index.At(n) -> {row_parent(n,m,c) == Some{d} : Maybe<&2,Index.At(n)>}) ->
    {vec_any_true(n,sup_has_child_vec(n,n,m,d,indices_vec(n))) == True{} : Bool}:
  match wit:
    case (c,hc):
      +c: Index.At(n) = c
      +ivs: Finite.Vec(Index.At(n),n) = indices_vec(n)
      +hcell: {Finite.get(Bool,n,sup_has_child_vec(n,n,m,d,ivs),c) == True{} : Bool} =
        Equal.trans(Bool,
          Finite.get(Bool,n,sup_has_child_vec(n,n,m,d,ivs),c),
          opt_idx_eq(n,row_parent(n,m,Finite.get(Index.At(n),n,ivs,c)),Some{d}),
          True{},
          get_sup_has_child_vec(n,n,m,d,ivs,c),
          Equal.trans(Bool,
            opt_idx_eq(n,row_parent(n,m,Finite.get(Index.At(n),n,ivs,c)),Some{d}),
            opt_idx_eq(n,row_parent(n,m,c),Some{d}),
            True{},
            Equal.cong(Index.At(n),Bool,x => opt_idx_eq(n,row_parent(n,m,x),Some{d}),
              Finite.get(Index.At(n),n,ivs,c),c,get_indices_vec(n,c)),
            opt_idx_eq_complete(n,row_parent(n,m,c),Some{d},hc)))
      vec_any_complete(n,sup_has_child_vec(n,n,m,d,ivs),c,hcell)

def certify_core_supported(+n: Nat, +m: Core<n>,
    origin_ok: @+d: Index.At(n) ->
      Either<&2,&2,{row_origin(n,m,d) == Syntax.SyntheticRoot{} : Syntax.Origin},
        {row_origin(n,m,d) == Syntax.User{} : Syntax.Origin}>,
    abs_ok: @+d: Index.At(n) -> {row_abstract(n,m,d) == True{} : Bool} ->
      ({row_parent(n,m,d) == None{} : Maybe<&2,Index.At(n)>} &
       ({row_ref(n,m,d) == FamilyRef.Basic{} : FamilyRef.Reference<Index.At(n)>} &
        ((@+c: Index.At(n) -> {row_parent(n,m,c) == Some{d} : Maybe<&2,Index.At(n)>} -> Empty) &
         ({group_at(n,m,d) == Defaults.unrestricted() : Builtin.Range} &
          Either<&1,&1,{row_mult(n,m,d) == Defaults.unrestricted() : Builtin.Range},
            {row_mult(n,m,d) == zero_zero_range() : Builtin.Range} &
            (@+c: Index.At(n) -> {row_abstract(n,m,c) == False{} : Bool} -> SuperPlus<n,m,c,d> -> Empty)>)))),
    super_ok: @+d: Index.At(n) -> @+s: Index.At(n) ->
      {row_super(n,m,d) == Some{s} : Maybe<&2,Index.At(n)>} ->
      ({row_abstract(n,m,s) == True{} : Bool} &
       {row_ref(n,m,d) == FamilyRef.Basic{} : FamilyRef.Reference<Index.At(n)>}),
    target_ok: @+d: Index.At(n) -> @+t: Index.At(n) ->
      {row_target(n,m,d) == Some{t} : Maybe<&2,Index.At(n)>} ->
      {row_origin(n,m,t) == Syntax.User{} : Syntax.Origin},
    group_ok: @+d: Index.At(n) -> Order.LE(1n,range_lower(group_at(n,m,d))) ->
      (&c: Index.At(n) -> {row_parent(n,m,c) == Some{d} : Maybe<&2,Index.At(n)>})) ->
    Supported<n,m>:
  +ivs: Finite.Vec(Index.At(n),n) = indices_vec(n)
  +ok0: {sup_tag_all_bool(0n,n,m) == True{} : Bool} =
    vec_certify_all(n,sup_clause_vec(0n,n,n,m,ivs),i => hbad => (
      +d: Index.At(n) = Finite.get(Index.At(n),n,ivs,i)
      +hfalse: {sup_origin_at(n,m,d) == False{} : Bool} =
        Equal.trans(Bool,sup_origin_at(n,m,d),Finite.get(Bool,n,sup_clause_vec(0n,n,n,m,ivs),i),False{},
          Equal.sym(Bool,Finite.get(Bool,n,sup_clause_vec(0n,n,n,m,ivs),i),sup_origin_at(n,m,d),
            get_sup_clause_vec(0n,n,n,m,ivs,i)),hbad)
      Logic.false_true(Equal.trans(Bool,False{},sup_origin_at(n,m,d),True{},
        Equal.sym(Bool,sup_origin_at(n,m,d),False{},hfalse),
        certify_sup_origin_use(n,m,d,origin_ok(d))))
    ))
  +ok1: {sup_tag_all_bool(1n,n,m) == True{} : Bool} =
    vec_certify_all(n,sup_clause_vec(1n,n,n,m,ivs),i => hbad => (
      +d: Index.At(n) = Finite.get(Index.At(n),n,ivs,i)
      +hfalse: {sup_abs_at(n,m,d) == False{} : Bool} =
        Equal.trans(Bool,sup_abs_at(n,m,d),Finite.get(Bool,n,sup_clause_vec(1n,n,n,m,ivs),i),False{},
          Equal.sym(Bool,Finite.get(Bool,n,sup_clause_vec(1n,n,n,m,ivs),i),sup_abs_at(n,m,d),
            get_sup_clause_vec(1n,n,n,m,ivs,i)),hbad)
      imp_refute(row_abstract(n,m,d),sup_abs_body_bool(n,m,d),hfalse,
        habs => certify_sup_abs_use(n,m,d,abs_ok(d,habs)))
    ))
  +ok2: {sup_tag_all_bool(2n,n,m) == True{} : Bool} =
    vec_certify_all(n,sup_clause_vec(2n,n,n,m,ivs),i => hbad => (
      +d: Index.At(n) = Finite.get(Index.At(n),n,ivs,i)
      +hfalse: {sup_super_at(n,m,d) == False{} : Bool} =
        Equal.trans(Bool,sup_super_at(n,m,d),Finite.get(Bool,n,sup_clause_vec(2n,n,n,m,ivs),i),False{},
          Equal.sym(Bool,Finite.get(Bool,n,sup_clause_vec(2n,n,n,m,ivs),i),sup_super_at(n,m,d),
            get_sup_clause_vec(2n,n,n,m,ivs,i)),hbad)
      Logic.false_true(Equal.trans(Bool,False{},sup_super_at(n,m,d),True{},
        Equal.sym(Bool,sup_super_at(n,m,d),False{},hfalse),
        certify_sup_super_step(n,m,d,row_super(n,m,d),{==},s => hs => super_ok(d,s,hs))))
    ))
  +ok3: {sup_tag_all_bool(3n,n,m) == True{} : Bool} =
    vec_certify_all(n,sup_clause_vec(3n,n,n,m,ivs),i => hbad => (
      +d: Index.At(n) = Finite.get(Index.At(n),n,ivs,i)
      +hfalse: {sup_target_at(n,m,d) == False{} : Bool} =
        Equal.trans(Bool,sup_target_at(n,m,d),Finite.get(Bool,n,sup_clause_vec(3n,n,n,m,ivs),i),False{},
          Equal.sym(Bool,Finite.get(Bool,n,sup_clause_vec(3n,n,n,m,ivs),i),sup_target_at(n,m,d),
            get_sup_clause_vec(3n,n,n,m,ivs,i)),hbad)
      Logic.false_true(Equal.trans(Bool,False{},sup_target_at(n,m,d),True{},
        Equal.sym(Bool,sup_target_at(n,m,d),False{},hfalse),
        certify_sup_target_step(n,m,d,row_target(n,m,d),{==},t => ht => target_ok(d,t,ht))))
    ))
  +ok4: {sup_tag_all_bool(4n,n,m) == True{} : Bool} =
    vec_certify_all(n,sup_clause_vec(4n,n,n,m,ivs),i => hbad => (
      +d: Index.At(n) = Finite.get(Index.At(n),n,ivs,i)
      +hfalse: {sup_group_at(n,m,d) == False{} : Bool} =
        Equal.trans(Bool,sup_group_at(n,m,d),Finite.get(Bool,n,sup_clause_vec(4n,n,n,m,ivs),i),False{},
          Equal.sym(Bool,Finite.get(Bool,n,sup_clause_vec(4n,n,n,m,ivs),i),sup_group_at(n,m,d),
            get_sup_clause_vec(4n,n,n,m,ivs,i)),hbad)
      imp_refute(DecideWF.is_le_nat(1n,range_lower(group_at(n,m,d))),
        vec_any_true(n,sup_has_child_vec(n,n,m,d,indices_vec(n))),hfalse,
        hpos => certify_sup_group_use(n,m,d,group_ok(d,DecideWF.le_of_bool(1n,range_lower(group_at(n,m,d)),hpos))))
    ))
  Supported{
    Lookup.and_join(sup_tag_all_bool(0n,n,m),
      Bool.and(sup_tag_all_bool(1n,n,m),Bool.and(sup_tag_all_bool(2n,n,m),Bool.and(sup_tag_all_bool(3n,n,m),sup_tag_all_bool(4n,n,m)))),
      ok0,
      Lookup.and_join(sup_tag_all_bool(1n,n,m),
        Bool.and(sup_tag_all_bool(2n,n,m),Bool.and(sup_tag_all_bool(3n,n,m),sup_tag_all_bool(4n,n,m))),
        ok1,
        Lookup.and_join(sup_tag_all_bool(2n,n,m),
          Bool.and(sup_tag_all_bool(3n,n,m),sup_tag_all_bool(4n,n,m)),
          ok2,
          Lookup.and_join(sup_tag_all_bool(3n,n,m),sup_tag_all_bool(4n,n,m),ok3,ok4))))
  }

def ref_has_parent_fwf_use(+n: Nat, +m: Core<n>, +sup: Supported<n,m>,
    +d: Index.At(n), +hpar: {row_parent(n,m,d) == None{} : Maybe<&2,Index.At(n)>},
    +eq_root: Bool, +heqr: {idx_eq(n,d,core_root(n,m)) == eq_root : Bool},
    hr_not_basic: {FamilyRef.kind(Index.At(n),row_ref(n,m,d)) == Syntax.Basic{} : Syntax.DeclKind} -> Empty,
    fwf: FamWF.WellFormed<Index.At(n),core_family(n,m)>) ->
    {False{} == True{} : Bool}:
  match eq_root:
    case True{}:
      with_fam_wf(Index.At(n),core_family(n,m),{False{} == True{} : Bool},fwf,
        ro => rs_wf => ps => up => pa => na => ik => ip => pr => sr => vb =>
        with_root_shape(Index.At(n),core_family(n,m),{False{} == True{} : Bool},rs_wf,
          rhp => rhr => rhs => rha => (
            +hdr: {d == core_root(n,m) : Index.At(n)} = idx_eq_sound(n,d,core_root(n,m),heqr)
            +href_d: {row_ref(n,m,d) == FamilyRef.Basic{} : FamilyRef.Reference<Index.At(n)>} =
              Equal.trans(FamilyRef.Reference<Index.At(n)>,row_ref(n,m,d),row_ref(n,m,core_root(n,m)),FamilyRef.Basic{},
                Equal.cong(Index.At(n),FamilyRef.Reference<Index.At(n)>,x => row_ref(n,m,x),d,core_root(n,m),hdr),
                rhr)
            Index.absurd({False{} == True{} : Bool},
              hr_not_basic(Equal.cong(FamilyRef.Reference<Index.At(n)>,Syntax.DeclKind,
                FamilyRef.kind(Index.At(n)),row_ref(n,m,d),FamilyRef.Basic{},href_d)))
          )))
    case False{}:
      with_fam_wf(Index.At(n),core_family(n,m),{False{} == True{} : Bool},fwf,
        ro => rs_wf => ps => up => pa => na => ik => ip => pr => sr => vb => (
          +habs: {row_abstract(n,m,d) == True{} : Bool} =
            pa(d,hpar,hdr => Logic.false_true(Equal.trans(Bool,False{},idx_eq(n,d,core_root(n,m)),True{},
              Equal.sym(Bool,idx_eq(n,d,core_root(n,m)),False{},heqr),
              idx_eq_complete(n,d,core_root(n,m),hdr))))
          +href_d: {row_ref(n,m,d) == FamilyRef.Basic{} : FamilyRef.Reference<Index.At(n)>} =
            supported_abstract_ref_basic(n,m,sup,d,habs)
          Index.absurd({False{} == True{} : Bool},
            hr_not_basic(Equal.cong(FamilyRef.Reference<Index.At(n)>,Syntax.DeclKind,
              FamilyRef.kind(Index.At(n)),row_ref(n,m,d),FamilyRef.Basic{},href_d)))
        ))

# Bridge helper: every non-basic reference declaration in a well-formed supported core has a parent.
def ref_has_parent_step(+n: Nat, +m: Core<n>, +wf: WellFormed<n,m>, +sup: Supported<n,m>,
    +d: Index.At(n), +par: Maybe<&2,Index.At(n)>,
    hpar: {row_parent(n,m,d) == par : Maybe<&2,Index.At(n)>},
    +eq_root: Bool, heqr: {idx_eq(n,d,core_root(n,m)) == eq_root : Bool},
    hr_not_basic: {FamilyRef.kind(Index.At(n),row_ref(n,m,d)) == Syntax.Basic{} : Syntax.DeclKind} -> Empty) ->
    {FamilyRef.present(Index.At(n),par) == True{} : Bool}:
  match par:
    case Some{p}: {==}
    case None{}:
      ref_has_parent_fwf_use(n,m,sup,d,hpar,eq_root,heqr,hr_not_basic,wf_to_family_wf(n,m,wf))

def reference_has_parent(+n: Nat, +m: Core<n>, +wf: WellFormed<n,m>, +sup: Supported<n,m>,
    +d: Index.At(n),
    hr_not_basic: {FamilyRef.kind(Index.At(n),row_ref(n,m,d)) == Syntax.Basic{} : Syntax.DeclKind} -> Empty) ->
    {FamilyRef.present(Index.At(n),row_parent(n,m,d)) == True{} : Bool}:
  ref_has_parent_step(n,m,wf,sup,d,row_parent(n,m,d),{==},idx_eq(n,d,core_root(n,m)),{==},hr_not_basic)

# Compile.EffectiveCore erasure adapter (Clafer/Compile/EffectiveCore.lean).
def entry_count(+ast: Traversal.AST) -> Nat:
  List.length(&2,Traversal.Located,Traversal.ast_entries(ast))

def erase_rows_vec(+ast: Traversal.AST, +k: Nat, +cs: Finite.Vec(Occurrence.At(ast),k)) ->
    Finite.Vec(Family.Row<Occurrence.At(ast)>,k):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match cs:
        case Finite.Cell{c,rest}:
          Finite.Cell{CompileFamily.row_at(ast,c),erase_rows_vec(ast,p,rest)}

def get_erase_rows_vec(+ast: Traversal.AST, +k: Nat, +cs: Finite.Vec(Occurrence.At(ast),k), +i: Index.At(k)) ->
    {Finite.get(Family.Row<Occurrence.At(ast)>,k,erase_rows_vec(ast,k,cs),i) ==
      CompileFamily.row_at(ast,Finite.get(Occurrence.At(ast),k,cs,i)) : Family.Row<Occurrence.At(ast)>}:
  match k:
    case 0n:
      Index.absurd({Finite.get(Family.Row<Occurrence.At(ast)>,0n,erase_rows_vec(ast,0n,cs),i) ==
        CompileFamily.row_at(ast,Finite.get(Occurrence.At(ast),0n,cs,i)) : Family.Row<Occurrence.At(ast)>},i)
    case 1n+p:
      match cs:
        case Finite.Cell{c,rest}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{j}: get_erase_rows_vec(ast,p,rest,j)

def erase_ids_vec(+ast: Traversal.AST, +k: Nat, +cs: Finite.Vec(Occurrence.At(ast),k)) ->
    Finite.Vec(Context.DeclId,k):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match cs:
        case Finite.Cell{c,rest}:
          Finite.Cell{Lookup.source_id(ast,c),erase_ids_vec(ast,p,rest)}

def get_erase_ids_vec(+ast: Traversal.AST, +k: Nat, +cs: Finite.Vec(Occurrence.At(ast),k), +i: Index.At(k)) ->
    {Finite.get(Context.DeclId,k,erase_ids_vec(ast,k,cs),i) ==
      Lookup.source_id(ast,Finite.get(Occurrence.At(ast),k,cs,i)) : Context.DeclId}:
  match k:
    case 0n:
      Index.absurd({Finite.get(Context.DeclId,0n,erase_ids_vec(ast,0n,cs),i) ==
        Lookup.source_id(ast,Finite.get(Occurrence.At(ast),0n,cs,i)) : Context.DeclId},i)
    case 1n+p:
      match cs:
        case Finite.Cell{c,rest}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{j}: get_erase_ids_vec(ast,p,rest,j)

def erase_group_at(+ast: Traversal.AST, +c: Occurrence.At(ast)) -> Builtin.Range:
  Defaults.group_range(Syntax.effective_group(Syntax.group(Occurrence.declaration(ast,c))))

def erase_groups_vec(+ast: Traversal.AST, +k: Nat, +cs: Finite.Vec(Occurrence.At(ast),k)) ->
    Finite.Vec(Builtin.Range,k):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match cs:
        case Finite.Cell{c,rest}:
          Finite.Cell{erase_group_at(ast,c),erase_groups_vec(ast,p,rest)}

def get_erase_groups_vec(+ast: Traversal.AST, +k: Nat, +cs: Finite.Vec(Occurrence.At(ast),k), +i: Index.At(k)) ->
    {Finite.get(Builtin.Range,k,erase_groups_vec(ast,k,cs),i) ==
      erase_group_at(ast,Finite.get(Occurrence.At(ast),k,cs,i)) : Builtin.Range}:
  match k:
    case 0n:
      Index.absurd({Finite.get(Builtin.Range,0n,erase_groups_vec(ast,0n,cs),i) ==
        erase_group_at(ast,Finite.get(Occurrence.At(ast),0n,cs,i)) : Builtin.Range},i)
    case 1n+p:
      match cs:
        case Finite.Cell{c,rest}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{j}: get_erase_groups_vec(ast,p,rest,j)

# [impl->req~clafer-effective-core~1]
def erase_code(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast)) -> Core<entry_count(ast)>:
  +n: Nat = entry_count(ast)
  +ivs: Finite.Vec(Occurrence.At(ast),n) = indices_vec(n)
  Core{
    CompileFamily.root_at(ast,root_fallback),
    erase_rows_vec(ast,n,ivs),
    erase_ids_vec(ast,n,ivs),
    erase_groups_vec(ast,n,ivs)
  }

def erase_row_eq(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast), +c: Occurrence.At(ast)) ->
    {row_at(entry_count(ast),erase_code(ast,root_fallback),c) == CompileFamily.row_at(ast,c) :
      Family.Row<Occurrence.At(ast)>}:
  +n: Nat = entry_count(ast)
  +ivs: Finite.Vec(Occurrence.At(ast),n) = indices_vec(n)
  Equal.trans(Family.Row<Occurrence.At(ast)>,
    Finite.get(Family.Row<Occurrence.At(ast)>,n,erase_rows_vec(ast,n,ivs),c),
    CompileFamily.row_at(ast,Finite.get(Occurrence.At(ast),n,ivs,c)),
    CompileFamily.row_at(ast,c),
    get_erase_rows_vec(ast,n,ivs,c),
    Equal.cong(Occurrence.At(ast),Family.Row<Occurrence.At(ast)>,x => CompileFamily.row_at(ast,x),
      Finite.get(Occurrence.At(ast),n,ivs,c),c,get_indices_vec(n,c)))

def erase_id_eq(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast), +c: Occurrence.At(ast)) ->
    {id_at(entry_count(ast),erase_code(ast,root_fallback),c) == Lookup.source_id(ast,c) : Context.DeclId}:
  +n: Nat = entry_count(ast)
  +ivs: Finite.Vec(Occurrence.At(ast),n) = indices_vec(n)
  Equal.trans(Context.DeclId,
    Finite.get(Context.DeclId,n,erase_ids_vec(ast,n,ivs),c),
    Lookup.source_id(ast,Finite.get(Occurrence.At(ast),n,ivs,c)),
    Lookup.source_id(ast,c),
    get_erase_ids_vec(ast,n,ivs,c),
    Equal.cong(Occurrence.At(ast),Context.DeclId,x => Lookup.source_id(ast,x),
      Finite.get(Occurrence.At(ast),n,ivs,c),c,get_indices_vec(n,c)))

def erase_group_eq(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast), +c: Occurrence.At(ast)) ->
    {group_at(entry_count(ast),erase_code(ast,root_fallback),c) == erase_group_at(ast,c) : Builtin.Range}:
  +n: Nat = entry_count(ast)
  +ivs: Finite.Vec(Occurrence.At(ast),n) = indices_vec(n)
  Equal.trans(Builtin.Range,
    Finite.get(Builtin.Range,n,erase_groups_vec(ast,n,ivs),c),
    erase_group_at(ast,Finite.get(Occurrence.At(ast),n,ivs,c)),
    erase_group_at(ast,c),
    get_erase_groups_vec(ast,n,ivs,c),
    Equal.cong(Occurrence.At(ast),Builtin.Range,x => erase_group_at(ast,x),
      Finite.get(Occurrence.At(ast),n,ivs,c),c,get_indices_vec(n,c)))

def erase_depths_vec(+ast: Traversal.AST, +k: Nat, +cs: Finite.Vec(Occurrence.At(ast),k)) ->
    Finite.Vec(Nat,k):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match cs:
        case Finite.Cell{c,rest}: Finite.Cell{Occurrence.depth(ast,c),erase_depths_vec(ast,p,rest)}

def get_erase_depths_vec(+ast: Traversal.AST, +k: Nat, +cs: Finite.Vec(Occurrence.At(ast),k), +i: Index.At(k)) ->
    {Finite.get(Nat,k,erase_depths_vec(ast,k,cs),i) ==
      Occurrence.depth(ast,Finite.get(Occurrence.At(ast),k,cs,i)) : Nat}:
  match k:
    case 0n:
      Index.absurd({Finite.get(Nat,0n,erase_depths_vec(ast,0n,cs),i) ==
        Occurrence.depth(ast,Finite.get(Occurrence.At(ast),0n,cs,i)) : Nat},i)
    case 1n+p:
      match cs:
        case Finite.Cell{c,rest}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{j}: get_erase_depths_vec(ast,p,rest,j)

def erase_sranks_vec(+ast: Traversal.AST, +table: List<&2,ValRank.Entry>,
    +k: Nat, +cs: Finite.Vec(Occurrence.At(ast),k)) -> Finite.Vec(Nat,k):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match cs:
        case Finite.Cell{c,rest}:
          Finite.Cell{ValRank.value(table,Lookup.source_id(ast,c)),erase_sranks_vec(ast,table,p,rest)}

def get_erase_sranks_vec(+ast: Traversal.AST, +table: List<&2,ValRank.Entry>,
    +k: Nat, +cs: Finite.Vec(Occurrence.At(ast),k), +i: Index.At(k)) ->
    {Finite.get(Nat,k,erase_sranks_vec(ast,table,k,cs),i) ==
      ValRank.value(table,Lookup.source_id(ast,Finite.get(Occurrence.At(ast),k,cs,i))) : Nat}:
  match k:
    case 0n:
      Index.absurd({Finite.get(Nat,0n,erase_sranks_vec(ast,table,0n,cs),i) ==
        ValRank.value(table,Lookup.source_id(ast,Finite.get(Occurrence.At(ast),0n,cs,i))) : Nat},i)
    case 1n+p:
      match cs:
        case Finite.Cell{c,rest}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{j}: get_erase_sranks_vec(ast,table,p,rest,j)

def transport_le(-a1: Nat, -a2: Nat, -b1: Nat, -b2: Nat,
    ea: {a1 == a2 : Nat}, eb: {b1 == b2 : Nat}, h: Order.LE(1n+a1,b1)) -> Order.LE(1n+a2,b2):
  %ea : Order.LE(1n+_,b2)
  %eb : Order.LE(1n+a1,_)
  h

def transport_valid_range(-r1: Builtin.Range, -r2: Builtin.Range,
    eq: {r1 == r2 : Builtin.Range}, h: Defaults.ValidRange(r1)) -> Defaults.ValidRange(r2):
  %eq : Defaults.ValidRange(_)
  h

def cong_plus(-A: Data, -B: Type, -f: @+x: A -> B, +a: A, -b: A, eq: {a == b : A}) -> {f(a) == f(b) : B}:
  %eq : {f(a) == f(_) : B}
  {==}

# [proof->req~clafer-effective-core~1]
def erase_shape_preserved(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +c: Occurrence.At(ast),
    parent_known: @+id: Context.DeclId ->
      {Occurrence.parent(ast,c) == Some{id} : Maybe<&2,Context.DeclId>} -> Occurrence.Known(ast,id)) ->
    {row_shape(entry_count(ast),erase_code(ast,root_fallback),c) ==
      Recipe.Code{Syntax.kind(Syntax.reference(Occurrence.declaration(ast,c))),
        FamilyRef.present(Context.DeclId,Occurrence.parent(ast,c)),
        Syntax.name(Occurrence.declaration(ast,c)),
        Syntax.effective_multiplicity(Syntax.multiplicity(Occurrence.declaration(ast,c)))} : Recipe.Code}:
  Equal.trans(Recipe.Code,
    row_shape(entry_count(ast),erase_code(ast,root_fallback),c),
    Family.shape(Occurrence.At(ast),CompileFamily.row_at(ast,c)),
    Recipe.Code{Syntax.kind(Syntax.reference(Occurrence.declaration(ast,c))),
      FamilyRef.present(Context.DeclId,Occurrence.parent(ast,c)),
      Syntax.name(Occurrence.declaration(ast,c)),
      Syntax.effective_multiplicity(Syntax.multiplicity(Occurrence.declaration(ast,c)))},
    cong_plus(Family.Row<Occurrence.At(ast)>,Recipe.Code,r => Family.shape(Occurrence.At(ast),r),
      row_at(entry_count(ast),erase_code(ast,root_fallback),c),CompileFamily.row_at(ast,c),
      erase_row_eq(ast,root_fallback,c)),
    CompileFamily.shape_preserved(ast,hnodup,c,parent_known))

def erase_root_origin_use(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +c: Occurrence.At(ast),
    +horig_eq: {row_origin(entry_count(ast),erase_code(ast,root_fallback),c) == Syntax.origin(Occurrence.declaration(ast,c)) : Syntax.Origin},
    ro_pair: (Family.OriginAt(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),c,Syntax.SyntheticRoot{}) -> {c == CompileFamily.root_at(ast,root_fallback) : Occurrence.At(ast)}) &
      ({c == CompileFamily.root_at(ast,root_fallback) : Occurrence.At(ast)} -> Family.OriginAt(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),c,Syntax.SyntheticRoot{}))) ->
    {wf_root_origin_at(entry_count(ast),erase_code(ast,root_fallback),c) == True{} : Bool}:
  match ro_pair:
    case (to_r,from_r):
      +n: Nat = entry_count(ast)
      +m: Core<n> = erase_code(ast,root_fallback)
      +r0: Occurrence.At(ast) = CompileFamily.root_at(ast,root_fallback)
      root_origin_clause_true(n,m,c,DecideWF.is_synth_root(row_origin(n,m,c)),idx_eq(n,c,r0),{==},{==},
        (ho => to_r(Equal.trans(Syntax.Origin,Syntax.origin(Occurrence.declaration(ast,c)),row_origin(n,m,c),Syntax.SyntheticRoot{},
          Equal.sym(Syntax.Origin,row_origin(n,m,c),Syntax.origin(Occurrence.declaration(ast,c)),horig_eq),ho)),
         hc => Equal.trans(Syntax.Origin,row_origin(n,m,c),Syntax.origin(Occurrence.declaration(ast,c)),Syntax.SyntheticRoot{},
          horig_eq,from_r(hc))))

def erase_root_shape_use(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +er0: {row_at(entry_count(ast),erase_code(ast,root_fallback),CompileFamily.root_at(ast,root_fallback)) ==
      CompileFamily.row_at(ast,CompileFamily.root_at(ast,root_fallback)) : Family.Row<Occurrence.At(ast)>},
    rshape_f: FamWF.RootShape<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>) ->
    {wf_root_shape_bool(entry_count(ast),erase_code(ast,root_fallback)) == True{} : Bool}:
  with_root_shape(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),
    {wf_root_shape_bool(entry_count(ast),erase_code(ast,root_fallback)) == True{} : Bool},rshape_f,
    rhp => rhr => rhs => rha => (
      +n: Nat = entry_count(ast)
      +m: Core<n> = erase_code(ast,root_fallback)
      +r0: Occurrence.At(ast) = CompileFamily.root_at(ast,root_fallback)
      +rhp2: {row_parent(n,m,r0) == None{} : Maybe<&2,Occurrence.At(ast)>} =
        Equal.trans(Maybe<&2,Occurrence.At(ast)>,row_parent(n,m,r0),
          Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,r0)),None{},
          Equal.cong(Family.Row<Occurrence.At(ast)>,Maybe<&2,Occurrence.At(ast)>,Family.parent(Occurrence.At(ast)),row_at(n,m,r0),CompileFamily.row_at(ast,r0),er0),rhp)
      +rhr2: {row_ref(n,m,r0) == FamilyRef.Basic{} : FamilyRef.Reference<Occurrence.At(ast)>} =
        Equal.trans(FamilyRef.Reference<Occurrence.At(ast)>,row_ref(n,m,r0),
          Family.reference(Occurrence.At(ast),CompileFamily.row_at(ast,r0)),FamilyRef.Basic{},
          Equal.cong(Family.Row<Occurrence.At(ast)>,FamilyRef.Reference<Occurrence.At(ast)>,Family.reference(Occurrence.At(ast)),row_at(n,m,r0),CompileFamily.row_at(ast,r0),er0),rhr)
      +rhs2: {row_super(n,m,r0) == None{} : Maybe<&2,Occurrence.At(ast)>} =
        Equal.trans(Maybe<&2,Occurrence.At(ast)>,row_super(n,m,r0),
          Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,r0)),None{},
          Equal.cong(Family.Row<Occurrence.At(ast)>,Maybe<&2,Occurrence.At(ast)>,Family.super(Occurrence.At(ast)),row_at(n,m,r0),CompileFamily.row_at(ast,r0),er0),rhs)
      +rha2: {row_abstract(n,m,r0) == False{} : Bool} =
        Equal.trans(Bool,row_abstract(n,m,r0),
          Family.abstract(Occurrence.At(ast),CompileFamily.row_at(ast,r0)),False{},
          Equal.cong(Family.Row<Occurrence.At(ast)>,Bool,Family.abstract(Occurrence.At(ast)),row_at(n,m,r0),CompileFamily.row_at(ast,r0),er0),rha)
      Lookup.and_join(is_none_idx(n,row_parent(n,m,r0)),
        Bool.and(ref_is_basic(n,row_ref(n,m,r0)),Bool.and(is_none_idx(n,row_super(n,m,r0)),Bool.not(row_abstract(n,m,r0)))),
        is_none_idx_complete(n,row_parent(n,m,r0),rhp2),
        Lookup.and_join(ref_is_basic(n,row_ref(n,m,r0)),
          Bool.and(is_none_idx(n,row_super(n,m,r0)),Bool.not(row_abstract(n,m,r0))),
          ref_is_basic_complete(n,row_ref(n,m,r0),rhr2),
          Lookup.and_join(is_none_idx(n,row_super(n,m,r0)),Bool.not(row_abstract(n,m,r0)),
            is_none_idx_complete(n,row_super(n,m,r0),rhs2),
            Equal.cong(Bool,Bool,Bool.not,row_abstract(n,m,r0),False{},rha2))))
    ))

def erase_prim_shape_use(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +c: Occurrence.At(ast),
    +er: {row_at(entry_count(ast),erase_code(ast,root_fallback),c) == CompileFamily.row_at(ast,c) : Family.Row<Occurrence.At(ast)>},
    ps_f: FamWF.PrimitiveShape<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),c>) ->
    FamWF.PrimitiveShape<Occurrence.At(ast),core_family(entry_count(ast),erase_code(ast,root_fallback)),c>:
  with_prim_shape(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),c,
    FamWF.PrimitiveShape<Occurrence.At(ast),core_family(entry_count(ast),erase_code(ast,root_fallback)),c>,ps_f,
    php => phr => phs => (
      +n: Nat = entry_count(ast)
      +m: Core<n> = erase_code(ast,root_fallback)
      +r0: Occurrence.At(ast) = CompileFamily.root_at(ast,root_fallback)
      FamWF.PrimitiveShape{
        Equal.trans(Maybe<&2,Occurrence.At(ast)>,row_parent(n,m,c),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c)),Some{r0},
          Equal.cong(Family.Row<Occurrence.At(ast)>,Maybe<&2,Occurrence.At(ast)>,Family.parent(Occurrence.At(ast)),row_at(n,m,c),CompileFamily.row_at(ast,c),er),php),
        Equal.trans(FamilyRef.Reference<Occurrence.At(ast)>,row_ref(n,m,c),Family.reference(Occurrence.At(ast),CompileFamily.row_at(ast,c)),FamilyRef.Basic{},
          Equal.cong(Family.Row<Occurrence.At(ast)>,FamilyRef.Reference<Occurrence.At(ast)>,Family.reference(Occurrence.At(ast)),row_at(n,m,c),CompileFamily.row_at(ast,c),er),phr),
        Equal.trans(Maybe<&2,Occurrence.At(ast)>,row_super(n,m,c),Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),None{},
          Equal.cong(Family.Row<Occurrence.At(ast)>,Maybe<&2,Occurrence.At(ast)>,Family.super(Occurrence.At(ast)),row_at(n,m,c),CompileFamily.row_at(ast,c),er),phs)
      }
    ))

def erase_unique_prim_use(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +c: Occurrence.At(ast), +o: Occurrence.At(ast),
    uniq_co: @+dom: Syntax.PrimitiveDomain ->
      {Syntax.origin(Occurrence.declaration(ast,c)) == Syntax.Primitive{dom} : Syntax.Origin} ->
      {Syntax.origin(Occurrence.declaration(ast,o)) == Syntax.Primitive{dom} : Syntax.Origin} ->
      {Occurrence.entry(ast,c) == Occurrence.entry(ast,o) : Traversal.Located},
    pw2: &dom: Syntax.PrimitiveDomain ->
      ({row_origin(entry_count(ast),erase_code(ast,root_fallback),c) == Syntax.Primitive{dom} : Syntax.Origin} &
       {row_origin(entry_count(ast),erase_code(ast,root_fallback),o) == Syntax.Primitive{dom} : Syntax.Origin})) ->
    {idx_eq(entry_count(ast),c,o) == True{} : Bool}:
  match pw2:
    case (dom,(hc,ho)):
      +n: Nat = entry_count(ast)
      +m: Core<n> = erase_code(ast,root_fallback)
      +dom: Syntax.PrimitiveDomain = dom
      +hc_ast: {Syntax.origin(Occurrence.declaration(ast,c)) == Syntax.Primitive{dom} : Syntax.Origin} =
        Equal.trans(Syntax.Origin,Syntax.origin(Occurrence.declaration(ast,c)),row_origin(n,m,c),Syntax.Primitive{dom},
          Equal.sym(Syntax.Origin,row_origin(n,m,c),Syntax.origin(Occurrence.declaration(ast,c)),
            Equal.cong(Family.Row<Occurrence.At(ast)>,Syntax.Origin,Family.origin(Occurrence.At(ast)),row_at(n,m,c),CompileFamily.row_at(ast,c),erase_row_eq(ast,root_fallback,c))),hc)
      +ho_ast: {Syntax.origin(Occurrence.declaration(ast,o)) == Syntax.Primitive{dom} : Syntax.Origin} =
        Equal.trans(Syntax.Origin,Syntax.origin(Occurrence.declaration(ast,o)),row_origin(n,m,o),Syntax.Primitive{dom},
          Equal.sym(Syntax.Origin,row_origin(n,m,o),Syntax.origin(Occurrence.declaration(ast,o)),
            Equal.cong(Family.Row<Occurrence.At(ast)>,Syntax.Origin,Family.origin(Occurrence.At(ast)),row_at(n,m,o),CompileFamily.row_at(ast,o),erase_row_eq(ast,root_fallback,o))),ho)
      idx_eq_complete(n,c,o,
        Lookup.source_id_injective_cert(ast,hnodup,c,o,
          Equal.cong(Traversal.Located,Context.DeclId,Lookup.entry_id,
            Occurrence.entry(ast,c),Occurrence.entry(ast,o),
            uniq_co(dom,hc_ast,ho_ast))))

def erase_bounds_use(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    valid_bounds: @+c: Occurrence.At(ast) ->
      Defaults.ValidRange(Syntax.effective_multiplicity(Syntax.multiplicity(Occurrence.declaration(ast,c)))) &
      Defaults.ValidRange(erase_group_at(ast,c)),
    dec_m: Either<&2,&2,{vec_all_true(entry_count(ast),wf_mult_bounds_vec(entry_count(ast),entry_count(ast),erase_code(ast,root_fallback),indices_vec(entry_count(ast)))) == True{} : Bool},
      VecBad<entry_count(ast),wf_mult_bounds_vec(entry_count(ast),entry_count(ast),erase_code(ast,root_fallback),indices_vec(entry_count(ast)))>>) ->
    {Bool.and(vec_all_true(entry_count(ast),wf_mult_bounds_vec(entry_count(ast),entry_count(ast),erase_code(ast,root_fallback),indices_vec(entry_count(ast)))),
      vec_all_true(entry_count(ast),wf_group_bounds_vec(entry_count(ast),entry_count(ast),erase_code(ast,root_fallback),indices_vec(entry_count(ast))))) == True{} : Bool}:
  match dec_m:
    case Inr{VecBad{i,hbad}}:
      +n: Nat = entry_count(ast)
      +m: Core<n> = erase_code(ast,root_fallback)
      +ivs: Finite.Vec(Occurrence.At(ast),n) = indices_vec(n)
      +i: Occurrence.At(ast) = i
      +c: Occurrence.At(ast) = Finite.get(Occurrence.At(ast),n,ivs,i)
      +erc: {row_at(n,m,c) == CompileFamily.row_at(ast,c) : Family.Row<Occurrence.At(ast)>} = erase_row_eq(ast,root_fallback,c)
      +hfalse: {wf_mult_bounds_at(n,m,c) == False{} : Bool} =
        Equal.trans(Bool,wf_mult_bounds_at(n,m,c),Finite.get(Bool,n,wf_mult_bounds_vec(n,n,m,ivs),i),False{},
          Equal.sym(Bool,Finite.get(Bool,n,wf_mult_bounds_vec(n,n,m,ivs),i),wf_mult_bounds_at(n,m,c),
            get_wf_mult_bounds_vec(n,n,m,ivs,i)),hbad)
      +vb_m: Defaults.ValidRange(row_mult(n,m,c)) =
        transport_valid_range(Syntax.effective_multiplicity(Syntax.multiplicity(Occurrence.declaration(ast,c))),row_mult(n,m,c),
          Equal.sym(Builtin.Range,row_mult(n,m,c),Syntax.effective_multiplicity(Syntax.multiplicity(Occurrence.declaration(ast,c))),
            Equal.cong(Family.Row<Occurrence.At(ast)>,Builtin.Range,Family.multiplicity(Occurrence.At(ast)),row_at(n,m,c),CompileFamily.row_at(ast,c),erc)),
          CompileFamily.first_valid_range(
            Syntax.effective_multiplicity(Syntax.multiplicity(Occurrence.declaration(ast,c))),
            erase_group_at(ast,c),valid_bounds(c)))
      Index.absurd({Bool.and(vec_all_true(n,wf_mult_bounds_vec(n,n,m,ivs)),vec_all_true(n,wf_group_bounds_vec(n,n,m,ivs))) == True{} : Bool},
        Logic.false_true(Equal.trans(Bool,False{},wf_mult_bounds_at(n,m,c),True{},
          Equal.sym(Bool,wf_mult_bounds_at(n,m,c),False{},hfalse),
          valid_range_to_bool(row_mult(n,m,c),vb_m))))
    case Inl{ok_m}:
      +n: Nat = entry_count(ast)
      +m: Core<n> = erase_code(ast,root_fallback)
      +ivs: Finite.Vec(Occurrence.At(ast),n) = indices_vec(n)
      Lookup.and_join(vec_all_true(n,wf_mult_bounds_vec(n,n,m,ivs)),vec_all_true(n,wf_group_bounds_vec(n,n,m,ivs)),
        ok_m,
        vec_certify_all(n,wf_group_bounds_vec(n,n,m,ivs),i => hbad => (
          +c: Occurrence.At(ast) = Finite.get(Occurrence.At(ast),n,ivs,i)
          +hfalse: {wf_group_bounds_at(n,m,c) == False{} : Bool} =
            Equal.trans(Bool,wf_group_bounds_at(n,m,c),Finite.get(Bool,n,wf_group_bounds_vec(n,n,m,ivs),i),False{},
              Equal.sym(Bool,Finite.get(Bool,n,wf_group_bounds_vec(n,n,m,ivs),i),wf_group_bounds_at(n,m,c),
                get_wf_group_bounds_vec(n,n,m,ivs,i)),hbad)
          +vb_g: Defaults.ValidRange(group_at(n,m,c)) =
            transport_valid_range(erase_group_at(ast,c),group_at(n,m,c),
              Equal.sym(Builtin.Range,group_at(n,m,c),erase_group_at(ast,c),erase_group_eq(ast,root_fallback,c)),
              CompileFamily.second_valid_range(
                Syntax.effective_multiplicity(Syntax.multiplicity(Occurrence.declaration(ast,c))),
                erase_group_at(ast,c),valid_bounds(c)))
          Logic.false_true(Equal.trans(Bool,False{},wf_group_bounds_at(n,m,c),True{},
            Equal.sym(Bool,wf_group_bounds_at(n,m,c),False{},hfalse),
            valid_range_to_bool(group_at(n,m,c),vb_g)))
        )))

# [proof->req~clafer-effective-core~1]
def erase_well_formed(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    input: CompileInput.Input<ast>) ->
    WellFormed<entry_count(ast),erase_code(ast,root_fallback)>:
  match input:
    case CompileInput.Input{AstWF.WellFormed{unique_ids,(rw,hrw),root_origin,root_shape,parent_exists,parent_depth,parentless_abstract,nested_abstract,primitive_shape,unique_domains,targets_resolved,supers_resolved,inheritance_kind,inheritance_parent,Facts.Ranked{s_table,s_facts},valid_bounds,defaults,constraints_resolved},rn,un,att}:
      +n: Nat = entry_count(ast)
      +m: Core<n> = erase_code(ast,root_fallback)
      +ivs: Finite.Vec(Occurrence.At(ast),n) = indices_vec(n)
      +parent_depth: Facts.ParentFacts(ast) = parent_depth
      +s_table: List<&2,ValRank.Entry> = s_table
      +s_facts: Facts.SuperFacts(ast,s_table) = s_facts
      +pr: Finite.Vec(Nat,n) = erase_depths_vec(ast,n,ivs)
      +sr: Finite.Vec(Nat,n) = erase_sranks_vec(ast,s_table,n,ivs)
      +rw: Occurrence.At(ast) = rw
      +hrw: {Occurrence.id(ast,rw) == Traversal.ast_root(ast) : Context.DeclId} = hrw
      +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool} =
        Lookup.certify_nodup_ids(Traversal.ast_entries(ast),unique_ids)
      +hprim: {CompileInput.prim_shapes_ok(Traversal.ast_root(ast),Traversal.ast_entries(ast)) == True{} : Bool} =
        CompileInput.certify_prim_shapes(ast,primitive_shape)
      +r0: Occurrence.At(ast) = CompileFamily.root_at(ast,root_fallback)
      +h_root_id: {Lookup.source_id(ast,r0) == Traversal.ast_root(ast) : Context.DeclId} =
        Lookup.find_or_known_id(Traversal.ast_entries(ast),Traversal.ast_root(ast),root_fallback,rw,hrw)
      +ok0: {vec_all_true(n,wf_root_origin_vec(n,n,m,ivs)) == True{} : Bool} =
        vec_certify_all(n,wf_root_origin_vec(n,n,m,ivs),i => hbad => (
          +c: Occurrence.At(ast) = Finite.get(Occurrence.At(ast),n,ivs,i)
          +hfalse: {wf_root_origin_at(n,m,c) == False{} : Bool} =
            Equal.trans(Bool,wf_root_origin_at(n,m,c),Finite.get(Bool,n,wf_root_origin_vec(n,n,m,ivs),i),False{},
              Equal.sym(Bool,Finite.get(Bool,n,wf_root_origin_vec(n,n,m,ivs),i),wf_root_origin_at(n,m,c),
                get_wf_root_origin_vec(n,n,m,ivs,i)),hbad)
          +horig_eq: {row_origin(n,m,c) == Syntax.origin(Occurrence.declaration(ast,c)) : Syntax.Origin} =
            Equal.cong(Family.Row<Occurrence.At(ast)>,Syntax.Origin,Family.origin(Occurrence.At(ast)),
              row_at(n,m,c),CompileFamily.row_at(ast,c),erase_row_eq(ast,root_fallback,c))
          Logic.false_true(Equal.trans(Bool,False{},wf_root_origin_at(n,m,c),True{},
            Equal.sym(Bool,wf_root_origin_at(n,m,c),False{},hfalse),
            erase_root_origin_use(ast,root_fallback,c,horig_eq,
              CompileFamily.mk_root_origin(ast,root_fallback,hnodup,h_root_id,c,root_origin(c)))))
        ))
      +ok1: {wf_root_shape_bool(n,m) == True{} : Bool} =
        erase_root_shape_use(ast,root_fallback,erase_row_eq(ast,root_fallback,r0),
          CompileFamily.mk_root_shape(ast,root_fallback,root_shape(r0,h_root_id)))
      +ok2: {vec_all_true(n,wf_prim_shape_vec(n,n,m,ivs)) == True{} : Bool} =
        vec_certify_all(n,wf_prim_shape_vec(n,n,m,ivs),i => hbad => (
          +c: Occurrence.At(ast) = Finite.get(Occurrence.At(ast),n,ivs,i)
          +er: {row_at(n,m,c) == CompileFamily.row_at(ast,c) : Family.Row<Occurrence.At(ast)>} = erase_row_eq(ast,root_fallback,c)
          +hfalse: {wf_prim_shape_at(n,m,c) == False{} : Bool} =
            Equal.trans(Bool,wf_prim_shape_at(n,m,c),Finite.get(Bool,n,wf_prim_shape_vec(n,n,m,ivs),i),False{},
              Equal.sym(Bool,Finite.get(Bool,n,wf_prim_shape_vec(n,n,m,ivs),i),wf_prim_shape_at(n,m,c),
                get_wf_prim_shape_vec(n,n,m,ivs,i)),hbad)
          Logic.false_true(Equal.trans(Bool,False{},wf_prim_shape_at(n,m,c),True{},
            Equal.sym(Bool,wf_prim_shape_at(n,m,c),False{},hfalse),
            prim_shape_clause_true(n,m,c,row_origin(n,m,c),{==},d => hd => (
              +hd_ast: {Syntax.origin(Occurrence.declaration(ast,c)) == Syntax.Primitive{d} : Syntax.Origin} =
                Equal.trans(Syntax.Origin,Syntax.origin(Occurrence.declaration(ast,c)),row_origin(n,m,c),Syntax.Primitive{d},
                  Equal.sym(Syntax.Origin,row_origin(n,m,c),Syntax.origin(Occurrence.declaration(ast,c)),
                    Equal.cong(Family.Row<Occurrence.At(ast)>,Syntax.Origin,Family.origin(Occurrence.At(ast)),row_at(n,m,c),CompileFamily.row_at(ast,c),er)),hd)
              erase_prim_shape_use(ast,root_fallback,c,er,
                CompileFamily.mk_prim_shape(ast,root_fallback,hnodup,h_root_id,c,d,CompileInput.prim_clause_at(ast,hprim,c,d,hd_ast)))
            ))))
        ))
      +ok3: {wf_pair_grid_bool(0n,n,m,pr,sr) == True{} : Bool} =
        certify_pair_grid(0n,n,m,pr,sr,c => o => hbad =>
          imp_refute(DecideWF.same_prim_origin(row_origin(n,m,c),row_origin(n,m,o)),idx_eq(n,c,o),hbad,
            hsame => erase_unique_prim_use(ast,root_fallback,hnodup,c,o,
              dom => hc_a => ho_a => unique_domains(c,o,dom,hc_a,ho_a),
              same_prim_sound_witness(row_origin(n,m,c),row_origin(n,m,o),hsame))))
      +ok4: {vec_all_true(n,wf_parentless_abs_vec(n,n,m,ivs)) == True{} : Bool} =
        vec_certify_all(n,wf_parentless_abs_vec(n,n,m,ivs),i => hbad => (
          +c: Occurrence.At(ast) = Finite.get(Occurrence.At(ast),n,ivs,i)
          +er: {row_at(n,m,c) == CompileFamily.row_at(ast,c) : Family.Row<Occurrence.At(ast)>} = erase_row_eq(ast,root_fallback,c)
          +hfalse: {wf_parentless_abs_at(n,m,c) == False{} : Bool} =
            Equal.trans(Bool,wf_parentless_abs_at(n,m,c),Finite.get(Bool,n,wf_parentless_abs_vec(n,n,m,ivs),i),False{},
              Equal.sym(Bool,Finite.get(Bool,n,wf_parentless_abs_vec(n,n,m,ivs),i),wf_parentless_abs_at(n,m,c),
                get_wf_parentless_abs_vec(n,n,m,ivs,i)),hbad)
          imp_refute(Bool.and(is_none_idx(n,row_parent(n,m,c)),Bool.not(idx_eq(n,c,r0))),
            row_abstract(n,m,c),hfalse,
            hand => (
              +hp_none_m: {row_parent(n,m,c) == None{} : Maybe<&2,Occurrence.At(ast)>} =
                is_none_idx_sound(n,row_parent(n,m,c),Lookup.and_left(is_none_idx(n,row_parent(n,m,c)),Bool.not(idx_eq(n,c,r0)),hand))
              +hp_none_f: {Lookup.resolve_option(ast,Occurrence.parent(ast,c)) == None{} : Maybe<&2,Occurrence.At(ast)>} =
                Equal.trans(Maybe<&2,Occurrence.At(ast)>,Lookup.resolve_option(ast,Occurrence.parent(ast,c)),row_parent(n,m,c),None{},
                  Equal.sym(Maybe<&2,Occurrence.At(ast)>,row_parent(n,m,c),Lookup.resolve_option(ast,Occurrence.parent(ast,c)),
                    Equal.cong(Family.Row<Occurrence.At(ast)>,Maybe<&2,Occurrence.At(ast)>,Family.parent(Occurrence.At(ast)),row_at(n,m,c),CompileFamily.row_at(ast,c),er)),
                  hp_none_m)
              +habs_ast: {Syntax.abstract(Occurrence.declaration(ast,c)) == True{} : Bool} =
                parentless_abstract(c,
                  Lookup.resolve_option_to_none(ast,hnodup,Occurrence.parent(ast,c),pid => hpid => parent_exists(c,pid,hpid),hp_none_f),
                  hid_eq => Logic.false_true(Equal.trans(Bool,False{},idx_eq(n,c,r0),True{},
                    Equal.sym(Bool,idx_eq(n,c,r0),False{},
                      not_true_to_false(idx_eq(n,c,r0),Lookup.and_right(is_none_idx(n,row_parent(n,m,c)),Bool.not(idx_eq(n,c,r0)),hand))),
                    idx_eq_complete(n,c,r0,
                      Lookup.source_id_injective_cert(ast,hnodup,c,r0,
                        Equal.trans(Context.DeclId,Lookup.source_id(ast,c),Traversal.ast_root(ast),Lookup.source_id(ast,r0),
                          hid_eq,Equal.sym(Context.DeclId,Lookup.source_id(ast,r0),Traversal.ast_root(ast),h_root_id)))))))
              Equal.trans(Bool,row_abstract(n,m,c),Syntax.abstract(Occurrence.declaration(ast,c)),True{},
                Equal.cong(Family.Row<Occurrence.At(ast)>,Bool,Family.abstract(Occurrence.At(ast)),row_at(n,m,c),CompileFamily.row_at(ast,c),er),
                habs_ast)
            ))
        ))
      +ok5: {wf_pair_grid_bool(1n,n,m,pr,sr) == True{} : Bool} =
        certify_pair_grid(1n,n,m,pr,sr,c => o => hbad =>
          imp_refute(Bool.and(opt_idx_eq(n,row_parent(n,m,c),Some{o}),row_abstract(n,m,c)),
            row_abstract(n,m,o),hbad,
            hand => (
              +erc: {row_at(n,m,c) == CompileFamily.row_at(ast,c) : Family.Row<Occurrence.At(ast)>} = erase_row_eq(ast,root_fallback,c)
              +ero: {row_at(n,m,o) == CompileFamily.row_at(ast,o) : Family.Row<Occurrence.At(ast)>} = erase_row_eq(ast,root_fallback,o)
              +hp_f: {Lookup.resolve_option(ast,Occurrence.parent(ast,c)) == Some{o} : Maybe<&2,Occurrence.At(ast)>} =
                Equal.trans(Maybe<&2,Occurrence.At(ast)>,Lookup.resolve_option(ast,Occurrence.parent(ast,c)),row_parent(n,m,c),Some{o},
                  Equal.sym(Maybe<&2,Occurrence.At(ast)>,row_parent(n,m,c),Lookup.resolve_option(ast,Occurrence.parent(ast,c)),
                    Equal.cong(Family.Row<Occurrence.At(ast)>,Maybe<&2,Occurrence.At(ast)>,Family.parent(Occurrence.At(ast)),row_at(n,m,c),CompileFamily.row_at(ast,c),erc)),
                  opt_idx_eq_sound(n,row_parent(n,m,c),Some{o},Lookup.and_left(opt_idx_eq(n,row_parent(n,m,c),Some{o}),row_abstract(n,m,c),hand)))
              +habs_c: {Syntax.abstract(Occurrence.declaration(ast,c)) == True{} : Bool} =
                Equal.trans(Bool,Syntax.abstract(Occurrence.declaration(ast,c)),row_abstract(n,m,c),True{},
                  Equal.sym(Bool,row_abstract(n,m,c),Syntax.abstract(Occurrence.declaration(ast,c)),
                    Equal.cong(Family.Row<Occurrence.At(ast)>,Bool,Family.abstract(Occurrence.At(ast)),row_at(n,m,c),CompileFamily.row_at(ast,c),erc)),
                  Lookup.and_right(opt_idx_eq(n,row_parent(n,m,c),Some{o}),row_abstract(n,m,c),hand))
              Equal.trans(Bool,row_abstract(n,m,o),Syntax.abstract(Occurrence.declaration(ast,o)),True{},
                Equal.cong(Family.Row<Occurrence.At(ast)>,Bool,Family.abstract(Occurrence.At(ast)),row_at(n,m,o),CompileFamily.row_at(ast,o),ero),
                nested_abstract(c,o,CompileFamily.parent_eq_to_id(ast,root_fallback,c,o,hp_f),habs_c))
            )))
      +ok6: {wf_pair_grid_bool(2n,n,m,pr,sr) == True{} : Bool} =
        certify_pair_grid(2n,n,m,pr,sr,c => o => hbad =>
          imp_refute(opt_idx_eq(n,row_super(n,m,c),Some{o}),
            Kinds.check(FamilyRef.kind(Occurrence.At(ast),row_ref(n,m,c)),FamilyRef.kind(Occurrence.At(ast),row_ref(n,m,o))),hbad,
            hs => (
              +erc: {row_at(n,m,c) == CompileFamily.row_at(ast,c) : Family.Row<Occurrence.At(ast)>} = erase_row_eq(ast,root_fallback,c)
              +ero: {row_at(n,m,o) == CompileFamily.row_at(ast,o) : Family.Row<Occurrence.At(ast)>} = erase_row_eq(ast,root_fallback,o)
              +hs_f: {Lookup.resolve_option(ast,Syntax.super(Occurrence.declaration(ast,c))) == Some{o} : Maybe<&2,Occurrence.At(ast)>} =
                Equal.trans(Maybe<&2,Occurrence.At(ast)>,Lookup.resolve_option(ast,Syntax.super(Occurrence.declaration(ast,c))),row_super(n,m,c),Some{o},
                  Equal.sym(Maybe<&2,Occurrence.At(ast)>,row_super(n,m,c),Lookup.resolve_option(ast,Syntax.super(Occurrence.declaration(ast,c))),
                    Equal.cong(Family.Row<Occurrence.At(ast)>,Maybe<&2,Occurrence.At(ast)>,Family.super(Occurrence.At(ast)),row_at(n,m,c),CompileFamily.row_at(ast,c),erc)),
                  opt_idx_eq_sound(n,row_super(n,m,c),Some{o},hs))
              +hkc: {FamilyRef.kind(Occurrence.At(ast),row_ref(n,m,c)) == Syntax.kind(Syntax.reference(Occurrence.declaration(ast,c))) : Syntax.DeclKind} =
                Equal.trans(Syntax.DeclKind,FamilyRef.kind(Occurrence.At(ast),row_ref(n,m,c)),
                  FamilyRef.kind(Occurrence.At(ast),Lookup.reference(ast,c,Syntax.reference(Occurrence.declaration(ast,c)))),
                  Syntax.kind(Syntax.reference(Occurrence.declaration(ast,c))),
                  Equal.cong(Family.Row<Occurrence.At(ast)>,Syntax.DeclKind,r => FamilyRef.kind(Occurrence.At(ast),Family.reference(Occurrence.At(ast),r)),row_at(n,m,c),CompileFamily.row_at(ast,c),erc),
                  Lookup.reference_kind(ast,c,Syntax.reference(Occurrence.declaration(ast,c))))
              +hko: {FamilyRef.kind(Occurrence.At(ast),row_ref(n,m,o)) == Syntax.kind(Syntax.reference(Occurrence.declaration(ast,o))) : Syntax.DeclKind} =
                Equal.trans(Syntax.DeclKind,FamilyRef.kind(Occurrence.At(ast),row_ref(n,m,o)),
                  FamilyRef.kind(Occurrence.At(ast),Lookup.reference(ast,o,Syntax.reference(Occurrence.declaration(ast,o)))),
                  Syntax.kind(Syntax.reference(Occurrence.declaration(ast,o))),
                  Equal.cong(Family.Row<Occurrence.At(ast)>,Syntax.DeclKind,r => FamilyRef.kind(Occurrence.At(ast),Family.reference(Occurrence.At(ast),r)),row_at(n,m,o),CompileFamily.row_at(ast,o),ero),
                  Lookup.reference_kind(ast,o,Syntax.reference(Occurrence.declaration(ast,o))))
              Kinds.complete(FamilyRef.kind(Occurrence.At(ast),row_ref(n,m,c)),FamilyRef.kind(Occurrence.At(ast),row_ref(n,m,o)),
                CompileFamily.transport_can_extend(
                  Syntax.kind(Syntax.reference(Occurrence.declaration(ast,c))),
                  Syntax.kind(Syntax.reference(Occurrence.declaration(ast,o))),
                  FamilyRef.kind(Occurrence.At(ast),row_ref(n,m,c)),
                  FamilyRef.kind(Occurrence.At(ast),row_ref(n,m,o)),
                  hkc,hko,
                  inheritance_kind(c,o,CompileFamily.super_eq_to_id(ast,root_fallback,c,o,hs_f))))
            )))
      +ok7: {wf_pair_grid_bool(3n,n,m,pr,sr) == True{} : Bool} =
        certify_pair_grid(3n,n,m,pr,sr,c => o => hbad =>
          imp_refute(Bool.and(opt_idx_eq(n,row_super(n,m,c),Some{o}),Bool.not(is_none_idx(n,row_parent(n,m,o)))),
            opt_idx_eq(n,row_parent(n,m,c),row_parent(n,m,o)),hbad,
            hand => (
              +erc: {row_at(n,m,c) == CompileFamily.row_at(ast,c) : Family.Row<Occurrence.At(ast)>} = erase_row_eq(ast,root_fallback,c)
              +ero: {row_at(n,m,o) == CompileFamily.row_at(ast,o) : Family.Row<Occurrence.At(ast)>} = erase_row_eq(ast,root_fallback,o)
              +hs_f: {Lookup.resolve_option(ast,Syntax.super(Occurrence.declaration(ast,c))) == Some{o} : Maybe<&2,Occurrence.At(ast)>} =
                Equal.trans(Maybe<&2,Occurrence.At(ast)>,Lookup.resolve_option(ast,Syntax.super(Occurrence.declaration(ast,c))),row_super(n,m,c),Some{o},
                  Equal.sym(Maybe<&2,Occurrence.At(ast)>,row_super(n,m,c),Lookup.resolve_option(ast,Syntax.super(Occurrence.declaration(ast,c))),
                    Equal.cong(Family.Row<Occurrence.At(ast)>,Maybe<&2,Occurrence.At(ast)>,Family.super(Occurrence.At(ast)),row_at(n,m,c),CompileFamily.row_at(ast,c),erc)),
                  opt_idx_eq_sound(n,row_super(n,m,c),Some{o},Lookup.and_left(opt_idx_eq(n,row_super(n,m,c),Some{o}),Bool.not(is_none_idx(n,row_parent(n,m,o))),hand)))
              +hpo_eq: {row_parent(n,m,o) == Lookup.resolve_option(ast,Occurrence.parent(ast,o)) : Maybe<&2,Occurrence.At(ast)>} =
                Equal.cong(Family.Row<Occurrence.At(ast)>,Maybe<&2,Occurrence.At(ast)>,Family.parent(Occurrence.At(ast)),row_at(n,m,o),CompileFamily.row_at(ast,o),ero)
              +hpc_eq: {row_parent(n,m,c) == Lookup.resolve_option(ast,Occurrence.parent(ast,c)) : Maybe<&2,Occurrence.At(ast)>} =
                Equal.cong(Family.Row<Occurrence.At(ast)>,Maybe<&2,Occurrence.At(ast)>,Family.parent(Occurrence.At(ast)),row_at(n,m,c),CompileFamily.row_at(ast,c),erc)
              +hraw_eq: {Occurrence.parent(ast,c) == Occurrence.parent(ast,o) : Maybe<&2,Context.DeclId>} =
                inheritance_parent(c,o,CompileFamily.super_eq_to_id(ast,root_fallback,c,o,hs_f),
                  hpo_none => Logic.false_true(Equal.trans(Bool,False{},is_none_idx(n,row_parent(n,m,o)),True{},
                    Equal.sym(Bool,is_none_idx(n,row_parent(n,m,o)),False{},
                      not_true_to_false(is_none_idx(n,row_parent(n,m,o)),
                        Lookup.and_right(opt_idx_eq(n,row_super(n,m,c),Some{o}),Bool.not(is_none_idx(n,row_parent(n,m,o))),hand))),
                    is_none_idx_complete(n,row_parent(n,m,o),
                      Equal.trans(Maybe<&2,Occurrence.At(ast)>,row_parent(n,m,o),Lookup.resolve_option(ast,Occurrence.parent(ast,o)),None{},
                        hpo_eq,Lookup.resolve_option_of_none(ast,Occurrence.parent(ast,o),hpo_none))))))
              opt_idx_eq_complete(n,row_parent(n,m,c),row_parent(n,m,o),
                Equal.trans(Maybe<&2,Occurrence.At(ast)>,row_parent(n,m,c),Lookup.resolve_option(ast,Occurrence.parent(ast,c)),row_parent(n,m,o),
                  hpc_eq,
                  Equal.trans(Maybe<&2,Occurrence.At(ast)>,Lookup.resolve_option(ast,Occurrence.parent(ast,c)),Lookup.resolve_option(ast,Occurrence.parent(ast,o)),row_parent(n,m,o),
                    Equal.cong(Maybe<&2,Context.DeclId>,Maybe<&2,Occurrence.At(ast)>,x => Lookup.resolve_option(ast,x),Occurrence.parent(ast,c),Occurrence.parent(ast,o),hraw_eq),
                    Equal.sym(Maybe<&2,Occurrence.At(ast)>,row_parent(n,m,o),Lookup.resolve_option(ast,Occurrence.parent(ast,o)),hpo_eq))))
            )))
      +ok8: {wf_pair_grid_bool(4n,n,m,pr,sr) == True{} : Bool} =
        certify_pair_grid(4n,n,m,pr,sr,c => o => hbad =>
          imp_refute(opt_idx_eq(n,row_parent(n,m,c),Some{o}),
            DecideWF.is_le_nat(1n+Finite.get(Nat,n,pr,o),Finite.get(Nat,n,pr,c)),hbad,
            hp => (
              +erc: {row_at(n,m,c) == CompileFamily.row_at(ast,c) : Family.Row<Occurrence.At(ast)>} = erase_row_eq(ast,root_fallback,c)
              +hp_f: {Lookup.resolve_option(ast,Occurrence.parent(ast,c)) == Some{o} : Maybe<&2,Occurrence.At(ast)>} =
                Equal.trans(Maybe<&2,Occurrence.At(ast)>,Lookup.resolve_option(ast,Occurrence.parent(ast,c)),row_parent(n,m,c),Some{o},
                  Equal.sym(Maybe<&2,Occurrence.At(ast)>,row_parent(n,m,c),Lookup.resolve_option(ast,Occurrence.parent(ast,c)),
                    Equal.cong(Family.Row<Occurrence.At(ast)>,Maybe<&2,Occurrence.At(ast)>,Family.parent(Occurrence.At(ast)),row_at(n,m,c),CompileFamily.row_at(ast,c),erc)),
                  opt_idx_eq_sound(n,row_parent(n,m,c),Some{o},hp))
              +hdo: {Occurrence.depth(ast,o) == Finite.get(Nat,n,pr,o) : Nat} =
                Equal.sym(Nat,Finite.get(Nat,n,pr,o),Occurrence.depth(ast,o),
                  Equal.trans(Nat,Finite.get(Nat,n,pr,o),Occurrence.depth(ast,Finite.get(Occurrence.At(ast),n,ivs,o)),Occurrence.depth(ast,o),
                    get_erase_depths_vec(ast,n,ivs,o),
                    Equal.cong(Occurrence.At(ast),Nat,x => Occurrence.depth(ast,x),Finite.get(Occurrence.At(ast),n,ivs,o),o,get_indices_vec(n,o))))
              +hdc: {Occurrence.depth(ast,c) == Finite.get(Nat,n,pr,c) : Nat} =
                Equal.sym(Nat,Finite.get(Nat,n,pr,c),Occurrence.depth(ast,c),
                  Equal.trans(Nat,Finite.get(Nat,n,pr,c),Occurrence.depth(ast,Finite.get(Occurrence.At(ast),n,ivs,c)),Occurrence.depth(ast,c),
                    get_erase_depths_vec(ast,n,ivs,c),
                    Equal.cong(Occurrence.At(ast),Nat,x => Occurrence.depth(ast,x),Finite.get(Occurrence.At(ast),n,ivs,c),c,get_indices_vec(n,c))))
              le_to_bool(1n+Finite.get(Nat,n,pr,o),Finite.get(Nat,n,pr,c),
                transport_le(Occurrence.depth(ast,o),Finite.get(Nat,n,pr,o),Occurrence.depth(ast,c),Finite.get(Nat,n,pr,c),hdo,hdc,
                  Facts.parent_lower(ast,c,o,parent_depth,CompileFamily.parent_eq_to_id(ast,root_fallback,c,o,hp_f))))
            )))
      +ok9: {wf_pair_grid_bool(5n,n,m,pr,sr) == True{} : Bool} =
        certify_pair_grid(5n,n,m,pr,sr,c => o => hbad =>
          imp_refute(opt_idx_eq(n,row_super(n,m,c),Some{o}),
            DecideWF.is_le_nat(1n+Finite.get(Nat,n,sr,o),Finite.get(Nat,n,sr,c)),hbad,
            hs => (
              +erc: {row_at(n,m,c) == CompileFamily.row_at(ast,c) : Family.Row<Occurrence.At(ast)>} = erase_row_eq(ast,root_fallback,c)
              +hs_f: {Lookup.resolve_option(ast,Syntax.super(Occurrence.declaration(ast,c))) == Some{o} : Maybe<&2,Occurrence.At(ast)>} =
                Equal.trans(Maybe<&2,Occurrence.At(ast)>,Lookup.resolve_option(ast,Syntax.super(Occurrence.declaration(ast,c))),row_super(n,m,c),Some{o},
                  Equal.sym(Maybe<&2,Occurrence.At(ast)>,row_super(n,m,c),Lookup.resolve_option(ast,Syntax.super(Occurrence.declaration(ast,c))),
                    Equal.cong(Family.Row<Occurrence.At(ast)>,Maybe<&2,Occurrence.At(ast)>,Family.super(Occurrence.At(ast)),row_at(n,m,c),CompileFamily.row_at(ast,c),erc)),
                  opt_idx_eq_sound(n,row_super(n,m,c),Some{o},hs))
              +hso: {ValRank.value(s_table,Lookup.source_id(ast,o)) == Finite.get(Nat,n,sr,o) : Nat} =
                Equal.sym(Nat,Finite.get(Nat,n,sr,o),ValRank.value(s_table,Lookup.source_id(ast,o)),
                  Equal.trans(Nat,Finite.get(Nat,n,sr,o),ValRank.value(s_table,Lookup.source_id(ast,Finite.get(Occurrence.At(ast),n,ivs,o))),ValRank.value(s_table,Lookup.source_id(ast,o)),
                    get_erase_sranks_vec(ast,s_table,n,ivs,o),
                    Equal.cong(Occurrence.At(ast),Nat,x => ValRank.value(s_table,Lookup.source_id(ast,x)),Finite.get(Occurrence.At(ast),n,ivs,o),o,get_indices_vec(n,o))))
              +hsc: {ValRank.value(s_table,Lookup.source_id(ast,c)) == Finite.get(Nat,n,sr,c) : Nat} =
                Equal.sym(Nat,Finite.get(Nat,n,sr,c),ValRank.value(s_table,Lookup.source_id(ast,c)),
                  Equal.trans(Nat,Finite.get(Nat,n,sr,c),ValRank.value(s_table,Lookup.source_id(ast,Finite.get(Occurrence.At(ast),n,ivs,c))),ValRank.value(s_table,Lookup.source_id(ast,c)),
                    get_erase_sranks_vec(ast,s_table,n,ivs,c),
                    Equal.cong(Occurrence.At(ast),Nat,x => ValRank.value(s_table,Lookup.source_id(ast,x)),Finite.get(Occurrence.At(ast),n,ivs,c),c,get_indices_vec(n,c))))
              le_to_bool(1n+Finite.get(Nat,n,sr,o),Finite.get(Nat,n,sr,c),
                transport_le(ValRank.value(s_table,Lookup.source_id(ast,o)),Finite.get(Nat,n,sr,o),ValRank.value(s_table,Lookup.source_id(ast,c)),Finite.get(Nat,n,sr,c),hso,hsc,
                  Facts.super_lower(ast,s_table,c,o,s_facts,CompileFamily.super_eq_to_id(ast,root_fallback,c,o,hs_f))))
            )))
      +ok10_12: {Bool.and(vec_all_true(n,wf_mult_bounds_vec(n,n,m,ivs)),vec_all_true(n,wf_group_bounds_vec(n,n,m,ivs))) == True{} : Bool} =
        erase_bounds_use(ast,root_fallback,valid_bounds,vec_decide_all(n,wf_mult_bounds_vec(n,n,m,ivs)))
      +ok10: {vec_all_true(n,wf_mult_bounds_vec(n,n,m,ivs)) == True{} : Bool} =
        Lookup.and_left(vec_all_true(n,wf_mult_bounds_vec(n,n,m,ivs)),vec_all_true(n,wf_group_bounds_vec(n,n,m,ivs)),ok10_12)
      +ok12: {vec_all_true(n,wf_group_bounds_vec(n,n,m,ivs)) == True{} : Bool} =
        Lookup.and_right(vec_all_true(n,wf_mult_bounds_vec(n,n,m,ivs)),vec_all_true(n,wf_group_bounds_vec(n,n,m,ivs)),ok10_12)
      +ok11: {wf_pair_grid_bool(6n,n,m,pr,sr) == True{} : Bool} =
        certify_pair_grid(6n,n,m,pr,sr,c => o => hbad =>
          imp_refute(Lookup.id_eq(id_at(n,m,c),id_at(n,m,o)),idx_eq(n,c,o),hbad,
            hid => (
              +hid_m: {id_at(n,m,c) == id_at(n,m,o) : Context.DeclId} = Lookup.id_eq_sound(id_at(n,m,c),id_at(n,m,o),hid)
              +hid_ast: {Lookup.source_id(ast,c) == Lookup.source_id(ast,o) : Context.DeclId} =
                Equal.trans(Context.DeclId,Lookup.source_id(ast,c),id_at(n,m,c),Lookup.source_id(ast,o),
                  Equal.sym(Context.DeclId,id_at(n,m,c),Lookup.source_id(ast,c),erase_id_eq(ast,root_fallback,c)),
                  Equal.trans(Context.DeclId,id_at(n,m,c),id_at(n,m,o),Lookup.source_id(ast,o),
                    hid_m,erase_id_eq(ast,root_fallback,o)))
              idx_eq_complete(n,c,o,Lookup.source_id_injective_cert(ast,hnodup,c,o,hid_ast))
            )))
      +b0: Bool = vec_all_true(n,wf_root_origin_vec(n,n,m,ivs))
      +b1: Bool = wf_root_shape_bool(n,m)
      +b2: Bool = vec_all_true(n,wf_prim_shape_vec(n,n,m,ivs))
      +b3: Bool = wf_pair_grid_bool(0n,n,m,pr,sr)
      +b4: Bool = vec_all_true(n,wf_parentless_abs_vec(n,n,m,ivs))
      +b5: Bool = wf_pair_grid_bool(1n,n,m,pr,sr)
      +b6: Bool = wf_pair_grid_bool(2n,n,m,pr,sr)
      +b7: Bool = wf_pair_grid_bool(3n,n,m,pr,sr)
      +b8: Bool = wf_pair_grid_bool(4n,n,m,pr,sr)
      +b9: Bool = wf_pair_grid_bool(5n,n,m,pr,sr)
      +b10: Bool = vec_all_true(n,wf_mult_bounds_vec(n,n,m,ivs))
      +b11: Bool = wf_pair_grid_bool(6n,n,m,pr,sr)
      +b12: Bool = vec_all_true(n,wf_group_bounds_vec(n,n,m,ivs))
      +j11: {Bool.and(b11,b12) == True{} : Bool} = Lookup.and_join(b11,b12,ok11,ok12)
      +j10: {Bool.and(b10,Bool.and(b11,b12)) == True{} : Bool} = Lookup.and_join(b10,Bool.and(b11,b12),ok10,j11)
      +j9: {Bool.and(b9,Bool.and(b10,Bool.and(b11,b12))) == True{} : Bool} = Lookup.and_join(b9,Bool.and(b10,Bool.and(b11,b12)),ok9,j10)
      +j8: {Bool.and(b8,Bool.and(b9,Bool.and(b10,Bool.and(b11,b12)))) == True{} : Bool} = Lookup.and_join(b8,Bool.and(b9,Bool.and(b10,Bool.and(b11,b12))),ok8,j9)
      +j7: {Bool.and(b7,Bool.and(b8,Bool.and(b9,Bool.and(b10,Bool.and(b11,b12))))) == True{} : Bool} = Lookup.and_join(b7,Bool.and(b8,Bool.and(b9,Bool.and(b10,Bool.and(b11,b12)))),ok7,j8)
      +j6: {Bool.and(b6,Bool.and(b7,Bool.and(b8,Bool.and(b9,Bool.and(b10,Bool.and(b11,b12)))))) == True{} : Bool} = Lookup.and_join(b6,Bool.and(b7,Bool.and(b8,Bool.and(b9,Bool.and(b10,Bool.and(b11,b12))))),ok6,j7)
      +j5: {Bool.and(b5,Bool.and(b6,Bool.and(b7,Bool.and(b8,Bool.and(b9,Bool.and(b10,Bool.and(b11,b12))))))) == True{} : Bool} = Lookup.and_join(b5,Bool.and(b6,Bool.and(b7,Bool.and(b8,Bool.and(b9,Bool.and(b10,Bool.and(b11,b12)))))),ok5,j6)
      +j4: {Bool.and(b4,Bool.and(b5,Bool.and(b6,Bool.and(b7,Bool.and(b8,Bool.and(b9,Bool.and(b10,Bool.and(b11,b12)))))))) == True{} : Bool} = Lookup.and_join(b4,Bool.and(b5,Bool.and(b6,Bool.and(b7,Bool.and(b8,Bool.and(b9,Bool.and(b10,Bool.and(b11,b12))))))),ok4,j5)
      +j3: {Bool.and(b3,Bool.and(b4,Bool.and(b5,Bool.and(b6,Bool.and(b7,Bool.and(b8,Bool.and(b9,Bool.and(b10,Bool.and(b11,b12))))))))) == True{} : Bool} = Lookup.and_join(b3,Bool.and(b4,Bool.and(b5,Bool.and(b6,Bool.and(b7,Bool.and(b8,Bool.and(b9,Bool.and(b10,Bool.and(b11,b12)))))))),ok3,j4)
      +j2: {Bool.and(b2,Bool.and(b3,Bool.and(b4,Bool.and(b5,Bool.and(b6,Bool.and(b7,Bool.and(b8,Bool.and(b9,Bool.and(b10,Bool.and(b11,b12)))))))))) == True{} : Bool} = Lookup.and_join(b2,Bool.and(b3,Bool.and(b4,Bool.and(b5,Bool.and(b6,Bool.and(b7,Bool.and(b8,Bool.and(b9,Bool.and(b10,Bool.and(b11,b12))))))))),ok2,j3)
      +j1: {Bool.and(b1,Bool.and(b2,Bool.and(b3,Bool.and(b4,Bool.and(b5,Bool.and(b6,Bool.and(b7,Bool.and(b8,Bool.and(b9,Bool.and(b10,Bool.and(b11,b12))))))))))) == True{} : Bool} = Lookup.and_join(b1,Bool.and(b2,Bool.and(b3,Bool.and(b4,Bool.and(b5,Bool.and(b6,Bool.and(b7,Bool.and(b8,Bool.and(b9,Bool.and(b10,Bool.and(b11,b12)))))))))),ok1,j2)
      WellFormed{pr,sr,Lookup.and_join(b0,Bool.and(b1,Bool.and(b2,Bool.and(b3,Bool.and(b4,Bool.and(b5,Bool.and(b6,Bool.and(b7,Bool.and(b8,Bool.and(b9,Bool.and(b10,Bool.and(b11,b12))))))))))),ok0,j1)}
