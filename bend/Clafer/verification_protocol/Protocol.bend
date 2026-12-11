import Base
import ../verification_finite/Candidate.bend as Candidate
import ../verification_finite/Checker.bend as Checker
import ../verification_finite/Correctness.bend as Correctness
import ../structural_semantics/Core.bend as Core
import ../structural_semantics/Structural.bend as Structural
import ../compile_structure/Lookup.bend as Lookup
import ../syntax/Context.bend as Context
import ../syntax/Lists.bend as Lists
import ../validity/Facts.bend as Facts
import ../../DPGraph/multiplicity/Finite.bend as Finite
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/signature/Index.bend as Index

# SoSyM §6.1–6.2; Clafer.Verification.Protocol & ProtocolProofs:
# Deterministic finite raw-table candidate protocol with fixed 8-step error
# priority, constructive decoding into Candidate.Candidate, object-label
# bijection, raw-table fidelity, and soundness/completeness against
# Structural.StructuralSatisfies.

# ============================================================================
# Section 1: Pure Raw-Table Protocol Data Types & Accessors
# ============================================================================

# [impl->req~clafer-finite-checker~1]
type MemberRow is Data:
  MemberRow{+cls: Nat, +obj: Nat}

# [impl->req~clafer-finite-checker~1]
type LinkRow is Data:
  LinkRow{+cls: Nat, +src: Nat, +dst: Nat}

# [impl->req~clafer-finite-checker~1]
type RawCandidate is Data:
  RawCandidate{
    +objects: List<&2,Nat>,
    +root: Nat,
    +members: List<&2,MemberRow>,
    +containment: List<&2,LinkRow>,
    +references: List<&2,LinkRow>
  }

# [impl->req~clafer-finite-checker~1]
type InputError is Data:
  DuplicateObject{}
  MissingRoot{}
  DuplicateMembership{}
  DuplicateLink{}
  UnknownClass{}
  DanglingObject{}
  IllTyped{}

# [impl->req~clafer-finite-checker~1]
type VerifyResult is Data:
  Malformed{+err: InputError}
  Satisfies{}
  Violates{}

def member_cls(row: MemberRow) -> Nat:
  match row:
    case MemberRow{c,o}: c

def member_obj(row: MemberRow) -> Nat:
  match row:
    case MemberRow{c,o}: o

def link_cls(row: LinkRow) -> Nat:
  match row:
    case LinkRow{c,s,d}: c

def link_src(row: LinkRow) -> Nat:
  match row:
    case LinkRow{c,s,d}: s

def link_dst(row: LinkRow) -> Nat:
  match row:
    case LinkRow{c,s,d}: d

def raw_objects(r: RawCandidate) -> List<&2,Nat>:
  match r:
    case RawCandidate{objs,rt,ms,cs,rs}: objs

def raw_root(r: RawCandidate) -> Nat:
  match r:
    case RawCandidate{objs,rt,ms,cs,rs}: rt

def raw_members(r: RawCandidate) -> List<&2,MemberRow>:
  match r:
    case RawCandidate{objs,rt,ms,cs,rs}: ms

def raw_containment(r: RawCandidate) -> List<&2,LinkRow>:
  match r:
    case RawCandidate{objs,rt,ms,cs,rs}: cs

def raw_references(r: RawCandidate) -> List<&2,LinkRow>:
  match r:
    case RawCandidate{objs,rt,ms,cs,rs}: rs

def decl_nat(+n: Nat, +m: Core.Core<n>, +d: Index.At(n)) -> Nat:
  Context.decl_value(Core.id_at(n,m,d))

# ============================================================================
# Section 2: Row Equality, List Membership, Nodup & Indexing Helpers
# ============================================================================

def nat_eq_sym(+a: Nat, +b: Nat) -> {Nat.is_eq(a,b) == Nat.is_eq(b,a) : Bool}:
  match a:
    case 0n:
      match b:
        case 0n: {==}
        case 1n+q: {==}
    case 1n+p:
      match b:
        case 0n: {==}
        case 1n+q: nat_eq_sym(p,q)

def member_eq(a: MemberRow, b: MemberRow) -> Bool:
  match a b:
    case MemberRow{ca,oa} MemberRow{cb,ob}:
      Bool.and(Nat.is_eq(ca,cb),Nat.is_eq(oa,ob))

def member_row_congr(+c1: Nat, +c2: Nat, +o1: Nat, +o2: Nat,
    ec: {c1 == c2 : Nat}, eo: {o1 == o2 : Nat}) ->
    {MemberRow{c1,o1} == MemberRow{c2,o2} : MemberRow}:
  Equal.trans(MemberRow,MemberRow{c1,o1},MemberRow{c2,o1},MemberRow{c2,o2},
    Equal.cong(Nat,MemberRow,x => MemberRow{x,o1},c1,c2,ec),
    Equal.cong(Nat,MemberRow,y => MemberRow{c2,y},o1,o2,eo))

def member_row_eta(+row: MemberRow) ->
    {MemberRow{member_cls(row),member_obj(row)} == row : MemberRow}:
  match row:
    case MemberRow{c,o}: {==}

def member_eq_refl(+a: MemberRow) -> {member_eq(a,a) == True{} : Bool}:
  match a:
    case MemberRow{c,o}:
      Lookup.and_join(Nat.is_eq(c,c),Nat.is_eq(o,o),Facts.eq_refl(c),Facts.eq_refl(o))

def member_eq_sound(+a: MemberRow, +b: MemberRow, +h: {member_eq(a,b) == True{} : Bool}) ->
    {a == b : MemberRow}:
  match a b:
    case MemberRow{ca,oa} MemberRow{cb,ob}:
      member_row_congr(ca,cb,oa,ob,
        Facts.eq_sound(ca,cb,Lookup.and_left(Nat.is_eq(ca,cb),Nat.is_eq(oa,ob),h)),
        Facts.eq_sound(oa,ob,Lookup.and_right(Nat.is_eq(ca,cb),Nat.is_eq(oa,ob),h)))

def member_eq_complete(+a: MemberRow, -b: MemberRow, eq: {a == b : MemberRow}) ->
    {member_eq(a,b) == True{} : Bool}:
  %eq : {member_eq(a,_) == True{} : Bool}
  member_eq_refl(a)

def link_eq(a: LinkRow, b: LinkRow) -> Bool:
  match a b:
    case LinkRow{ca,sa,da} LinkRow{cb,sb,db}:
      Bool.and(Nat.is_eq(ca,cb),Bool.and(Nat.is_eq(sa,sb),Nat.is_eq(da,db)))

def link_row_congr(+c1: Nat, +c2: Nat, +s1: Nat, +s2: Nat, +d1: Nat, +d2: Nat,
    ec: {c1 == c2 : Nat}, es: {s1 == s2 : Nat}, ed: {d1 == d2 : Nat}) ->
    {LinkRow{c1,s1,d1} == LinkRow{c2,s2,d2} : LinkRow}:
  Equal.trans(LinkRow,LinkRow{c1,s1,d1},LinkRow{c2,s1,d1},LinkRow{c2,s2,d2},
    Equal.cong(Nat,LinkRow,x => LinkRow{x,s1,d1},c1,c2,ec),
    Equal.trans(LinkRow,LinkRow{c2,s1,d1},LinkRow{c2,s2,d1},LinkRow{c2,s2,d2},
      Equal.cong(Nat,LinkRow,y => LinkRow{c2,y,d1},s1,s2,es),
      Equal.cong(Nat,LinkRow,z => LinkRow{c2,s2,z},d1,d2,ed)))

def link_row_eta(+row: LinkRow) ->
    {LinkRow{link_cls(row),link_src(row),link_dst(row)} == row : LinkRow}:
  match row:
    case LinkRow{c,s,d}: {==}

def link_eq_refl(+a: LinkRow) -> {link_eq(a,a) == True{} : Bool}:
  match a:
    case LinkRow{c,s,d}:
      Lookup.and_join(Nat.is_eq(c,c),Bool.and(Nat.is_eq(s,s),Nat.is_eq(d,d)),
        Facts.eq_refl(c),
        Lookup.and_join(Nat.is_eq(s,s),Nat.is_eq(d,d),Facts.eq_refl(s),Facts.eq_refl(d)))

def link_eq_sound(+a: LinkRow, +b: LinkRow, +h: {link_eq(a,b) == True{} : Bool}) ->
    {a == b : LinkRow}:
  match a b:
    case LinkRow{ca,sa,da} LinkRow{cb,sb,db}:
      +ht: {Bool.and(Nat.is_eq(sa,sb),Nat.is_eq(da,db)) == True{} : Bool} =
        Lookup.and_right(Nat.is_eq(ca,cb),Bool.and(Nat.is_eq(sa,sb),Nat.is_eq(da,db)),h)
      link_row_congr(ca,cb,sa,sb,da,db,
        Facts.eq_sound(ca,cb,Lookup.and_left(Nat.is_eq(ca,cb),Bool.and(Nat.is_eq(sa,sb),Nat.is_eq(da,db)),h)),
        Facts.eq_sound(sa,sb,Lookup.and_left(Nat.is_eq(sa,sb),Nat.is_eq(da,db),ht)),
        Facts.eq_sound(da,db,Lookup.and_right(Nat.is_eq(sa,sb),Nat.is_eq(da,db),ht)))

def link_eq_complete(+a: LinkRow, -b: LinkRow, eq: {a == b : LinkRow}) ->
    {link_eq(a,b) == True{} : Bool}:
  %eq : {link_eq(a,_) == True{} : Bool}
  link_eq_refl(a)

# [impl->req~clafer-finite-checker~1]
def mem_nat(+x: Nat, xs: List<&2,Nat>) -> Bool:
  match xs:
    case []: False{}
    case y <> rest: Bool.or(Nat.is_eq(x,y),mem_nat(x,rest))

# [impl->req~clafer-finite-checker~1]
def nodup_nat(+xs: List<&2,Nat>) -> Bool:
  match xs:
    case []: True{}
    case x <> rest: Bool.and(Bool.not(mem_nat(x,rest)),nodup_nat(rest))

# [impl->req~clafer-finite-checker~1]
def mem_member(+x: MemberRow, xs: List<&2,MemberRow>) -> Bool:
  match xs:
    case []: False{}
    case y <> rest: Bool.or(member_eq(x,y),mem_member(x,rest))

# [impl->req~clafer-finite-checker~1]
def nodup_member(+xs: List<&2,MemberRow>) -> Bool:
  match xs:
    case []: True{}
    case x <> rest: Bool.and(Bool.not(mem_member(x,rest)),nodup_member(rest))

# [impl->req~clafer-finite-checker~1]
def mem_link(+x: LinkRow, xs: List<&2,LinkRow>) -> Bool:
  match xs:
    case []: False{}
    case y <> rest: Bool.or(link_eq(x,y),mem_link(x,rest))

# [impl->req~clafer-finite-checker~1]
def nodup_link(+xs: List<&2,LinkRow>) -> Bool:
  match xs:
    case []: True{}
    case x <> rest: Bool.and(Bool.not(mem_link(x,rest)),nodup_link(rest))

# [impl->req~clafer-finite-checker~1]
def list_nth_idx(+xs: List<&2,Nat>, i: Index.At(List.length(&2,Nat,xs))) -> Nat:
  Lists.get(Nat,xs,i)

def mem_nat_at_idx(+xs: List<&2,Nat>, +i: Index.At(List.length(&2,Nat,xs))) ->
    {mem_nat(list_nth_idx(xs,i),xs) == True{} : Bool}:
  match xs:
    case []:
      Index.absurd({mem_nat(list_nth_idx([],i),[]) == True{} : Bool},i)
    case y <> rest:
      match i:
        case Index.ZeroIndex{}:
          Core.or_left_true(Nat.is_eq(y,y),mem_nat(y,rest),Facts.eq_refl(y))
        case Index.NextIndex{j}:
          Core.or_right_true(Nat.is_eq(list_nth_idx(rest,j),y),
            mem_nat(list_nth_idx(rest,j),rest),mem_nat_at_idx(rest,j))

def not_mem_nat_at(+x: Nat, +xs: List<&2,Nat>,
    +hnot: {Bool.not(mem_nat(x,xs)) == True{} : Bool},
    +i: Index.At(List.length(&2,Nat,xs))) ->
    {Nat.is_eq(x,list_nth_idx(xs,i)) == False{} : Bool}:
  match xs:
    case []:
      Index.absurd({Nat.is_eq(x,list_nth_idx([],i)) == False{} : Bool},i)
    case y <> rest:
      match i:
        case Index.ZeroIndex{}:
          Lookup.not_or_left(Nat.is_eq(x,y),mem_nat(x,rest),hnot)
        case Index.NextIndex{j}:
          not_mem_nat_at(x,rest,Lookup.not_or_right(Nat.is_eq(x,y),mem_nat(x,rest),hnot),j)

def nodup_nth_inj(+xs: List<&2,Nat>, +hnodup: {nodup_nat(xs) == True{} : Bool},
    +i: Index.At(List.length(&2,Nat,xs)), +j: Index.At(List.length(&2,Nat,xs)),
    same: {list_nth_idx(xs,i) == list_nth_idx(xs,j) : Nat}) ->
    {i == j : Index.At(List.length(&2,Nat,xs))}:
  match xs:
    case []:
      Index.absurd({i == j : Index.At(0n)},i)
    case x <> rest:
      match i:
        case Index.ZeroIndex{}:
          match j:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{j2}:
              +hhead: {Bool.not(mem_nat(x,rest)) == True{} : Bool} =
                Lookup.and_left(Bool.not(mem_nat(x,rest)),nodup_nat(rest),hnodup)
              Index.absurd({Index.ZeroIndex{} == Index.NextIndex{j2} : Index.At(1n+List.length(&2,Nat,rest))},
                Correctness.false_absurd(Nat.is_eq(x,list_nth_idx(rest,j2)),
                  not_mem_nat_at(x,rest,hhead,j2),
                  Facts.eq_complete(x,list_nth_idx(rest,j2),same,Facts.eq_refl(x))))
        case Index.NextIndex{i2}:
          match j:
            case Index.ZeroIndex{}:
              +hhead: {Bool.not(mem_nat(x,rest)) == True{} : Bool} =
                Lookup.and_left(Bool.not(mem_nat(x,rest)),nodup_nat(rest),hnodup)
              Index.absurd({Index.NextIndex{i2} == Index.ZeroIndex{} : Index.At(1n+List.length(&2,Nat,rest))},
                Correctness.false_absurd(Nat.is_eq(x,list_nth_idx(rest,i2)),
                  not_mem_nat_at(x,rest,hhead,i2),
                  Facts.eq_complete(x,list_nth_idx(rest,i2),
                    Equal.sym(Nat,list_nth_idx(rest,i2),x,same),Facts.eq_refl(x))))
            case Index.NextIndex{j2}:
              +htail: {nodup_nat(rest) == True{} : Bool} =
                Lookup.and_right(Bool.not(mem_nat(x,rest)),nodup_nat(rest),hnodup)
              Equal.cong(Index.At(List.length(&2,Nat,rest)),Index.At(1n+List.length(&2,Nat,rest)),
                k => Index.NextIndex{k},i2,j2,nodup_nth_inj(rest,htail,i2,j2,same))

def shift_idx_opt(-k: Nat, o: Maybe<&2,Index.At(k)>) -> Maybe<&2,Index.At(1n+k)>:
  match o:
    case None{}: None{}
    case Some{i}: Some{Index.NextIndex{i}}

def find_nat_branch(-k: Nat, flag: Bool, rest_res: Maybe<&2,Index.At(k)>) ->
    Maybe<&2,Index.At(1n+k)>:
  match flag:
    case True{}: Some{Index.ZeroIndex{}}
    case False{}: shift_idx_opt(k,rest_res)

def find_nat(+xs: List<&2,Nat>, +x: Nat) -> Maybe<&2,Index.At(List.length(&2,Nat,xs))>:
  match xs:
    case []: None{}
    case y <> rest:
      find_nat_branch(List.length(&2,Nat,rest),Nat.is_eq(x,y),find_nat(rest,x))

def shift_idx_none(-k: Nat, +o: Maybe<&2,Index.At(k)>,
    h: {shift_idx_opt(k,o) == None{} : Maybe<&2,Index.At(1n+k)>}) ->
    {o == None{} : Maybe<&2,Index.At(k)>}:
  match o:
    case None{}: {==}
    case Some{i}:
      Lookup.some_none_absurd(Index.At(1n+k),{Some{i} == None{} : Maybe<&2,Index.At(k)>},
        Index.NextIndex{i},h)

def find_nat_not_none_step(+y: Nat, +rest: List<&2,Nat>, +x: Nat,
    +b: Bool, hb: {Nat.is_eq(x,y) == b : Bool},
    hmem: {Bool.or(b,mem_nat(x,rest)) == True{} : Bool},
    hnone: {find_nat_branch(List.length(&2,Nat,rest),b,find_nat(rest,x)) == None{} :
      Maybe<&2,Index.At(1n+List.length(&2,Nat,rest))>},
    cont: {mem_nat(x,rest) == True{} : Bool} ->
      {find_nat(rest,x) == None{} : Maybe<&2,Index.At(List.length(&2,Nat,rest))>} -> Empty) ->
    Empty:
  match b:
    case True{}:
      Lookup.some_none_absurd(Index.At(1n+List.length(&2,Nat,rest)),Empty,Index.ZeroIndex{},hnone)
    case False{}:
      cont(hmem,shift_idx_none(List.length(&2,Nat,rest),find_nat(rest,x),hnone))

def find_nat_not_none(+xs: List<&2,Nat>, +x: Nat,
    +hmem: {mem_nat(x,xs) == True{} : Bool},
    hnone: {find_nat(xs,x) == None{} : Maybe<&2,Index.At(List.length(&2,Nat,xs))>}) -> Empty:
  match xs:
    case []: Logic.false_true(hmem)
    case y <> rest:
      find_nat_not_none_step(y,rest,x,Nat.is_eq(x,y),{==},hmem,hnone,
        hm => hn => find_nat_not_none(rest,x,hm,hn))

def shift_some_nth(+y: Nat, +rest: List<&2,Nat>, +x: Nat,
    +o: Maybe<&2,Index.At(List.length(&2,Nat,rest))>,
    +i: Index.At(1n+List.length(&2,Nat,rest)),
    ho: {find_nat(rest,x) == o : Maybe<&2,Index.At(List.length(&2,Nat,rest))>},
    hshift: {shift_idx_opt(List.length(&2,Nat,rest),o) == Some{i} :
      Maybe<&2,Index.At(1n+List.length(&2,Nat,rest))>},
    cont: @+j: Index.At(List.length(&2,Nat,rest)) ->
      {find_nat(rest,x) == Some{j} : Maybe<&2,Index.At(List.length(&2,Nat,rest))>} ->
      {list_nth_idx(rest,j) == x : Nat}) ->
    {list_nth_idx(y <> rest,i) == x : Nat}:
  match o:
    case None{}:
      Lookup.none_some_absurd(Index.At(1n+List.length(&2,Nat,rest)),
        {list_nth_idx(y <> rest,i) == x : Nat},i,hshift)
    case Some{j}:
      +j: Index.At(List.length(&2,Nat,rest)) = j
      +hij: {Index.NextIndex{j} == i : Index.At(1n+List.length(&2,Nat,rest))} =
        Lookup.some_inj(Index.At(1n+List.length(&2,Nat,rest)),Index.NextIndex{j},i,hshift)
      %hij : {list_nth_idx(y <> rest,_) == x : Nat}
      cont(j,ho)

def find_nat_some_nth_step(+y: Nat, +rest: List<&2,Nat>, +x: Nat,
    +flag: Bool, +i: Index.At(1n+List.length(&2,Nat,rest)),
    hflag: {Nat.is_eq(x,y) == flag : Bool},
    found: {find_nat_branch(List.length(&2,Nat,rest),flag,find_nat(rest,x)) == Some{i} :
      Maybe<&2,Index.At(1n+List.length(&2,Nat,rest))>},
    cont: @+j: Index.At(List.length(&2,Nat,rest)) ->
      {find_nat(rest,x) == Some{j} : Maybe<&2,Index.At(List.length(&2,Nat,rest))>} ->
      {list_nth_idx(rest,j) == x : Nat}) ->
    {list_nth_idx(y <> rest,i) == x : Nat}:
  match flag:
    case True{}:
      +hzi: {Index.ZeroIndex{} == i : Index.At(1n+List.length(&2,Nat,rest))} =
        Lookup.some_inj(Index.At(1n+List.length(&2,Nat,rest)),Index.ZeroIndex{},i,found)
      %hzi : {list_nth_idx(y <> rest,_) == x : Nat}
      Equal.sym(Nat,x,y,Facts.eq_sound(x,y,hflag))
    case False{}:
      shift_some_nth(y,rest,x,find_nat(rest,x),i,{==},found,cont)

def find_nat_some_nth(+xs: List<&2,Nat>, +x: Nat,
    +i: Index.At(List.length(&2,Nat,xs)),
    found: {find_nat(xs,x) == Some{i} : Maybe<&2,Index.At(List.length(&2,Nat,xs))>}) ->
    {list_nth_idx(xs,i) == x : Nat}:
  match xs:
    case []:
      Index.absurd({list_nth_idx([],i) == x : Nat},i)
    case y <> rest:
      find_nat_some_nth_step(y,rest,x,Nat.is_eq(x,y),i,{==},found,
        j => hj => find_nat_some_nth(rest,x,j,hj))

def find_nat_at(+xs: List<&2,Nat>, +hnodup: {nodup_nat(xs) == True{} : Bool},
    +i: Index.At(List.length(&2,Nat,xs))) ->
    {find_nat(xs,list_nth_idx(xs,i)) == Some{i} : Maybe<&2,Index.At(List.length(&2,Nat,xs))>}:
  match xs:
    case []:
      Index.absurd({find_nat([],list_nth_idx([],i)) == Some{i} : Maybe<&2,Index.At(0n)>},i)
    case x <> rest:
      match i:
        case Index.ZeroIndex{}:
          Equal.cong(Bool,Maybe<&2,Index.At(1n+List.length(&2,Nat,rest))>,
            b => find_nat_branch(List.length(&2,Nat,rest),b,find_nat(rest,x)),
            Nat.is_eq(x,x),True{},Facts.eq_refl(x))
        case Index.NextIndex{j}:
          +hhead: {Bool.not(mem_nat(x,rest)) == True{} : Bool} =
            Lookup.and_left(Bool.not(mem_nat(x,rest)),nodup_nat(rest),hnodup)
          +htail: {nodup_nat(rest) == True{} : Bool} =
            Lookup.and_right(Bool.not(mem_nat(x,rest)),nodup_nat(rest),hnodup)
          +target: Nat = list_nth_idx(rest,j)
          +hne_xr: {Nat.is_eq(x,target) == False{} : Bool} = not_mem_nat_at(x,rest,hhead,j)
          +hne: {Nat.is_eq(target,x) == False{} : Bool} =
            Equal.trans(Bool,Nat.is_eq(target,x),Nat.is_eq(x,target),False{},
              nat_eq_sym(target,x),hne_xr)
          +hrec: {find_nat(rest,target) == Some{j} : Maybe<&2,Index.At(List.length(&2,Nat,rest))>} =
            find_nat_at(rest,htail,j)
          Equal.trans(Maybe<&2,Index.At(1n+List.length(&2,Nat,rest))>,
            find_nat_branch(List.length(&2,Nat,rest),Nat.is_eq(target,x),find_nat(rest,target)),
            shift_idx_opt(List.length(&2,Nat,rest),find_nat(rest,target)),
            Some{Index.NextIndex{j}},
            Equal.cong(Bool,Maybe<&2,Index.At(1n+List.length(&2,Nat,rest))>,
              b => find_nat_branch(List.length(&2,Nat,rest),b,find_nat(rest,target)),
              Nat.is_eq(target,x),False{},hne),
            Equal.cong(Maybe<&2,Index.At(List.length(&2,Nat,rest))>,
              Maybe<&2,Index.At(1n+List.length(&2,Nat,rest))>,
              shift_idx_opt(List.length(&2,Nat,rest)),find_nat(rest,target),Some{j},hrec))

def idx_of_nat_unwrap(-k: Nat, +o: Maybe<&2,Index.At(k)>,
    hne: {o == None{} : Maybe<&2,Index.At(k)>} -> Empty) -> Index.At(k):
  match o:
    case Some{i}: i
    case None{}: Index.absurd(Index.At(k),hne({==}))

# [impl->req~clafer-finite-checker~1]
def idx_of_nat(+xs: List<&2,Nat>, +x: Nat,
    +hmem: {mem_nat(x,xs) == True{} : Bool}) -> Index.At(List.length(&2,Nat,xs)):
  idx_of_nat_unwrap(List.length(&2,Nat,xs),find_nat(xs,x),
    hnone => find_nat_not_none(xs,x,hmem,hnone))

def idx_of_nat_unwrap_some(-k: Nat, +o: Maybe<&2,Index.At(k)>,
    hne: {o == None{} : Maybe<&2,Index.At(k)>} -> Empty,
    +i: Index.At(k), ho: {o == Some{i} : Maybe<&2,Index.At(k)>}) ->
    {idx_of_nat_unwrap(k,o,hne) == i : Index.At(k)}:
  match o:
    case Some{j}: Lookup.some_inj(Index.At(k),j,i,ho)
    case None{}:
      Lookup.none_some_absurd(Index.At(k),{idx_of_nat_unwrap(k,None{},hne) == i : Index.At(k)},i,ho)

def idx_of_nat_unwrap_irrel(-k: Nat, +o: Maybe<&2,Index.At(k)>,
    hne1: {o == None{} : Maybe<&2,Index.At(k)>} -> Empty,
    hne2: {o == None{} : Maybe<&2,Index.At(k)>} -> Empty) ->
    {idx_of_nat_unwrap(k,o,hne1) == idx_of_nat_unwrap(k,o,hne2) : Index.At(k)}:
  match o:
    case Some{i}: {==}
    case None{}:
      Index.absurd({idx_of_nat_unwrap(k,None{},hne1) == idx_of_nat_unwrap(k,None{},hne2) : Index.At(k)},
        hne1({==}))

def idx_of_nat_irrel(+xs: List<&2,Nat>, +x: Nat,
    +h1: {mem_nat(x,xs) == True{} : Bool},
    +h2: {mem_nat(x,xs) == True{} : Bool}) ->
    {idx_of_nat(xs,x,h1) == idx_of_nat(xs,x,h2) : Index.At(List.length(&2,Nat,xs))}:
  idx_of_nat_unwrap_irrel(List.length(&2,Nat,xs),find_nat(xs,x),
    hnone => find_nat_not_none(xs,x,h1,hnone),
    hnone => find_nat_not_none(xs,x,h2,hnone))

def list_nth_idx_of_nat_step(+xs: List<&2,Nat>, +x: Nat,
    +hmem: {mem_nat(x,xs) == True{} : Bool},
    +o: Maybe<&2,Index.At(List.length(&2,Nat,xs))>,
    +ho: {find_nat(xs,x) == o : Maybe<&2,Index.At(List.length(&2,Nat,xs))>}) ->
    {list_nth_idx(xs,idx_of_nat(xs,x,hmem)) == x : Nat}:
  match o:
    case None{}:
      Index.absurd({list_nth_idx(xs,idx_of_nat(xs,x,hmem)) == x : Nat},
        find_nat_not_none(xs,x,hmem,ho))
    case Some{i}:
      +i: Index.At(List.length(&2,Nat,xs)) = i
      +hidx: {idx_of_nat(xs,x,hmem) == i : Index.At(List.length(&2,Nat,xs))} =
        idx_of_nat_unwrap_some(List.length(&2,Nat,xs),find_nat(xs,x),
          hnone => find_nat_not_none(xs,x,hmem,hnone),i,ho)
      Equal.trans(Nat,list_nth_idx(xs,idx_of_nat(xs,x,hmem)),list_nth_idx(xs,i),x,
        Equal.cong(Index.At(List.length(&2,Nat,xs)),Nat,z => list_nth_idx(xs,z),
          idx_of_nat(xs,x,hmem),i,hidx),
        find_nat_some_nth(xs,x,i,ho))

def list_nth_idx_of_nat(+xs: List<&2,Nat>, +x: Nat,
    +hmem: {mem_nat(x,xs) == True{} : Bool}) ->
    {list_nth_idx(xs,idx_of_nat(xs,x,hmem)) == x : Nat}:
  list_nth_idx_of_nat_step(xs,x,hmem,find_nat(xs,x),{==})

def idx_of_nat_list_nth(+xs: List<&2,Nat>, +hnodup: {nodup_nat(xs) == True{} : Bool},
    +i: Index.At(List.length(&2,Nat,xs)),
    +hmem: {mem_nat(list_nth_idx(xs,i),xs) == True{} : Bool}) ->
    {idx_of_nat(xs,list_nth_idx(xs,i),hmem) == i : Index.At(List.length(&2,Nat,xs))}:
  idx_of_nat_unwrap_some(List.length(&2,Nat,xs),find_nat(xs,list_nth_idx(xs,i)),
    hnone => find_nat_not_none(xs,list_nth_idx(xs,i),hmem,hnone),
    i,find_nat_at(xs,hnodup,i))

# ============================================================================
# Section 3: Table Inventory Checks & Decoding into Candidate.Candidate
# ============================================================================

# [impl->req~clafer-finite-checker~1]
def has_decl_id(+n: Nat, +ids: Finite.Vec(Context.DeclId,n), +cls: Nat) -> Bool:
  match n:
    case 0n: False{}
    case 1n+p:
      match ids:
        case Finite.Cell{id,rest}:
          Bool.or(Nat.is_eq(Context.decl_value(id),cls),has_decl_id(p,rest,cls))

def has_decl_id_lift(+p: Nat, +id: Context.DeclId, +rest: Finite.Vec(Context.DeclId,p), +cls: Nat,
    sub: &j: Index.At(p) -> {Context.decl_value(Finite.get(Context.DeclId,p,rest,j)) == cls : Nat}) ->
    (&d: Index.At(1n+p) ->
      {Context.decl_value(Finite.get(Context.DeclId,1n+p,Finite.Cell{id,rest},d)) == cls : Nat}):
  match sub:
    case (j,hj): (Index.NextIndex{j},hj)

def has_decl_id_step(+p: Nat, +id: Context.DeclId, +rest: Finite.Vec(Context.DeclId,p), +cls: Nat,
    sp: Either<&2,&2,{Nat.is_eq(Context.decl_value(id),cls) == True{} : Bool},
      {has_decl_id(p,rest,cls) == True{} : Bool}>,
    rec: {has_decl_id(p,rest,cls) == True{} : Bool} ->
      (&j: Index.At(p) -> {Context.decl_value(Finite.get(Context.DeclId,p,rest,j)) == cls : Nat})) ->
    (&d: Index.At(1n+p) ->
      {Context.decl_value(Finite.get(Context.DeclId,1n+p,Finite.Cell{id,rest},d)) == cls : Nat}):
  match sp:
    case Inl{heq}: (Index.ZeroIndex{},Facts.eq_sound(Context.decl_value(id),cls,heq))
    case Inr{hrest}: has_decl_id_lift(p,id,rest,cls,rec(hrest))

def has_decl_id_sound(+n: Nat, +ids: Finite.Vec(Context.DeclId,n), +cls: Nat,
    +h: {has_decl_id(n,ids,cls) == True{} : Bool}) ->
    (&d: Index.At(n) -> {Context.decl_value(Finite.get(Context.DeclId,n,ids,d)) == cls : Nat}):
  match n:
    case 0n:
      Index.absurd(
        &d: Index.At(0n) -> {Context.decl_value(Finite.get(Context.DeclId,0n,ids,d)) == cls : Nat},
        Logic.false_true(h))
    case 1n+p:
      match ids:
        case Finite.Cell{id,rest}:
          has_decl_id_step(p,id,rest,cls,
            Correctness.or_split(Nat.is_eq(Context.decl_value(id),cls),has_decl_id(p,rest,cls),h),
            hr => has_decl_id_sound(p,rest,cls,hr))

def has_decl_id_complete(+n: Nat, +ids: Finite.Vec(Context.DeclId,n), +cls: Nat,
    +d: Index.At(n), hd: {Context.decl_value(Finite.get(Context.DeclId,n,ids,d)) == cls : Nat}) ->
    {has_decl_id(n,ids,cls) == True{} : Bool}:
  match n:
    case 0n: Index.absurd({False{} == True{} : Bool},d)
    case 1n+p:
      match ids:
        case Finite.Cell{id,rest}:
          match d:
            case Index.ZeroIndex{}:
              Core.or_left_true(Nat.is_eq(Context.decl_value(id),cls),has_decl_id(p,rest,cls),
                Facts.eq_complete(Context.decl_value(id),cls,hd,Facts.eq_refl(Context.decl_value(id))))
            case Index.NextIndex{j}:
              Core.or_right_true(Nat.is_eq(Context.decl_value(id),cls),has_decl_id(p,rest,cls),
                has_decl_id_complete(p,rest,cls,j,hd))

# [impl->req~clafer-finite-checker~1]
def members_classes_known(+n: Nat, +m: Core.Core<n>, +ms: List<&2,MemberRow>) -> Bool:
  match ms:
    case []: True{}
    case MemberRow{cls,obj} <> rest:
      Bool.and(has_decl_id(n,Core.core_ids(n,m),cls),members_classes_known(n,m,rest))

# [impl->req~clafer-finite-checker~1]
def links_classes_known(+n: Nat, +m: Core.Core<n>, +ls: List<&2,LinkRow>) -> Bool:
  match ls:
    case []: True{}
    case LinkRow{cls,src,dst} <> rest:
      Bool.and(has_decl_id(n,Core.core_ids(n,m),cls),links_classes_known(n,m,rest))

# [impl->req~clafer-finite-checker~1]
def all_classes_known(+n: Nat, +m: Core.Core<n>, +r: RawCandidate) -> Bool:
  Bool.and(members_classes_known(n,m,raw_members(r)),
    Bool.and(links_classes_known(n,m,raw_containment(r)),
      links_classes_known(n,m,raw_references(r))))

# [impl->req~clafer-finite-checker~1]
def members_objects_known(+objs: List<&2,Nat>, +ms: List<&2,MemberRow>) -> Bool:
  match ms:
    case []: True{}
    case MemberRow{cls,obj} <> rest:
      Bool.and(mem_nat(obj,objs),members_objects_known(objs,rest))

# [impl->req~clafer-finite-checker~1]
def links_objects_known(+objs: List<&2,Nat>, +ls: List<&2,LinkRow>) -> Bool:
  match ls:
    case []: True{}
    case LinkRow{cls,src,dst} <> rest:
      Bool.and(Bool.and(mem_nat(src,objs),mem_nat(dst,objs)),links_objects_known(objs,rest))

# [impl->req~clafer-finite-checker~1]
def all_objects_known(+r: RawCandidate) -> Bool:
  Bool.and(members_objects_known(raw_objects(r),raw_members(r)),
    Bool.and(links_objects_known(raw_objects(r),raw_containment(r)),
      links_objects_known(raw_objects(r),raw_references(r))))

def mem_link_append_lift(+row: LinkRow, +y: LinkRow, +rest: List<&2,LinkRow>, +ys: List<&2,LinkRow>,
    sub: Either<&2,&2,{mem_link(row,rest) == True{} : Bool},{mem_link(row,ys) == True{} : Bool}>) ->
    Either<&2,&2,{mem_link(row,y <> rest) == True{} : Bool},{mem_link(row,ys) == True{} : Bool}>:
  match sub:
    case Inl{h1}: Inl{Core.or_right_true(link_eq(row,y),mem_link(row,rest),h1)}
    case Inr{h2}: Inr{h2}

def mem_link_append_step(+row: LinkRow, +y: LinkRow, +rest: List<&2,LinkRow>, +ys: List<&2,LinkRow>,
    sp: Either<&2,&2,{link_eq(row,y) == True{} : Bool},
      {mem_link(row,List.append(&2,LinkRow,rest,ys)) == True{} : Bool}>,
    rec: {mem_link(row,List.append(&2,LinkRow,rest,ys)) == True{} : Bool} ->
      Either<&2,&2,{mem_link(row,rest) == True{} : Bool},{mem_link(row,ys) == True{} : Bool}>) ->
    Either<&2,&2,{mem_link(row,y <> rest) == True{} : Bool},{mem_link(row,ys) == True{} : Bool}>:
  match sp:
    case Inl{heq}: Inl{Core.or_left_true(link_eq(row,y),mem_link(row,rest),heq)}
    case Inr{hrest}: mem_link_append_lift(row,y,rest,ys,rec(hrest))

def mem_link_append_split(+row: LinkRow, +xs: List<&2,LinkRow>, +ys: List<&2,LinkRow>,
    +h: {mem_link(row,List.append(&2,LinkRow,xs,ys)) == True{} : Bool}) ->
    Either<&2,&2,{mem_link(row,xs) == True{} : Bool},{mem_link(row,ys) == True{} : Bool}>:
  match xs:
    case []: Inr{h}
    case y <> rest:
      mem_link_append_step(row,y,rest,ys,
        Correctness.or_split(link_eq(row,y),mem_link(row,List.append(&2,LinkRow,rest,ys)),h),
        hr => mem_link_append_split(row,rest,ys,hr))

def members_classes_at_step(+n: Nat, +m: Core.Core<n>, +row: MemberRow,
    +c0: Nat, +o0: Nat, +rest: List<&2,MemberRow>,
    +hhead: {has_decl_id(n,Core.core_ids(n,m),c0) == True{} : Bool},
    sp: Either<&2,&2,{member_eq(row,MemberRow{c0,o0}) == True{} : Bool},
      {mem_member(row,rest) == True{} : Bool}>,
    rec: {mem_member(row,rest) == True{} : Bool} ->
      {has_decl_id(n,Core.core_ids(n,m),member_cls(row)) == True{} : Bool}) ->
    {has_decl_id(n,Core.core_ids(n,m),member_cls(row)) == True{} : Bool}:
  match sp:
    case Inl{heq}:
      +hcls: {member_cls(row) == c0 : Nat} =
        Equal.cong(MemberRow,Nat,member_cls,row,MemberRow{c0,o0},
          member_eq_sound(row,MemberRow{c0,o0},heq))
      Equal.trans(Bool,has_decl_id(n,Core.core_ids(n,m),member_cls(row)),
        has_decl_id(n,Core.core_ids(n,m),c0),True{},
        Equal.cong(Nat,Bool,c => has_decl_id(n,Core.core_ids(n,m),c),member_cls(row),c0,hcls),
        hhead)
    case Inr{hrest}: rec(hrest)

def members_classes_known_at(+n: Nat, +m: Core.Core<n>, +ms: List<&2,MemberRow>,
    +hok: {members_classes_known(n,m,ms) == True{} : Bool},
    +row: MemberRow, +hmem: {mem_member(row,ms) == True{} : Bool}) ->
    {has_decl_id(n,Core.core_ids(n,m),member_cls(row)) == True{} : Bool}:
  match ms:
    case []:
      Index.absurd({has_decl_id(n,Core.core_ids(n,m),member_cls(row)) == True{} : Bool},
        Logic.false_true(hmem))
    case MemberRow{c0,o0} <> rest:
      members_classes_at_step(n,m,row,c0,o0,rest,
        Lookup.and_left(has_decl_id(n,Core.core_ids(n,m),c0),members_classes_known(n,m,rest),hok),
        Correctness.or_split(member_eq(row,MemberRow{c0,o0}),mem_member(row,rest),hmem),
        hr => members_classes_known_at(n,m,rest,
          Lookup.and_right(has_decl_id(n,Core.core_ids(n,m),c0),members_classes_known(n,m,rest),hok),
          row,hr))

def links_classes_at_step(+n: Nat, +m: Core.Core<n>, +row: LinkRow,
    +c0: Nat, +s0: Nat, +d0: Nat, +rest: List<&2,LinkRow>,
    +hhead: {has_decl_id(n,Core.core_ids(n,m),c0) == True{} : Bool},
    sp: Either<&2,&2,{link_eq(row,LinkRow{c0,s0,d0}) == True{} : Bool},
      {mem_link(row,rest) == True{} : Bool}>,
    rec: {mem_link(row,rest) == True{} : Bool} ->
      {has_decl_id(n,Core.core_ids(n,m),link_cls(row)) == True{} : Bool}) ->
    {has_decl_id(n,Core.core_ids(n,m),link_cls(row)) == True{} : Bool}:
  match sp:
    case Inl{heq}:
      +hcls: {link_cls(row) == c0 : Nat} =
        Equal.cong(LinkRow,Nat,link_cls,row,LinkRow{c0,s0,d0},
          link_eq_sound(row,LinkRow{c0,s0,d0},heq))
      Equal.trans(Bool,has_decl_id(n,Core.core_ids(n,m),link_cls(row)),
        has_decl_id(n,Core.core_ids(n,m),c0),True{},
        Equal.cong(Nat,Bool,c => has_decl_id(n,Core.core_ids(n,m),c),link_cls(row),c0,hcls),
        hhead)
    case Inr{hrest}: rec(hrest)

def links_classes_known_at(+n: Nat, +m: Core.Core<n>, +ls: List<&2,LinkRow>,
    +hok: {links_classes_known(n,m,ls) == True{} : Bool},
    +row: LinkRow, +hmem: {mem_link(row,ls) == True{} : Bool}) ->
    {has_decl_id(n,Core.core_ids(n,m),link_cls(row)) == True{} : Bool}:
  match ls:
    case []:
      Index.absurd({has_decl_id(n,Core.core_ids(n,m),link_cls(row)) == True{} : Bool},
        Logic.false_true(hmem))
    case LinkRow{c0,s0,d0} <> rest:
      links_classes_at_step(n,m,row,c0,s0,d0,rest,
        Lookup.and_left(has_decl_id(n,Core.core_ids(n,m),c0),links_classes_known(n,m,rest),hok),
        Correctness.or_split(link_eq(row,LinkRow{c0,s0,d0}),mem_link(row,rest),hmem),
        hr => links_classes_known_at(n,m,rest,
          Lookup.and_right(has_decl_id(n,Core.core_ids(n,m),c0),links_classes_known(n,m,rest),hok),
          row,hr))

def members_objects_at_step(+objs: List<&2,Nat>, +row: MemberRow,
    +c0: Nat, +o0: Nat, +rest: List<&2,MemberRow>,
    +hhead: {mem_nat(o0,objs) == True{} : Bool},
    sp: Either<&2,&2,{member_eq(row,MemberRow{c0,o0}) == True{} : Bool},
      {mem_member(row,rest) == True{} : Bool}>,
    rec: {mem_member(row,rest) == True{} : Bool} ->
      {mem_nat(member_obj(row),objs) == True{} : Bool}) ->
    {mem_nat(member_obj(row),objs) == True{} : Bool}:
  match sp:
    case Inl{heq}:
      +ho: {member_obj(row) == o0 : Nat} =
        Equal.cong(MemberRow,Nat,member_obj,row,MemberRow{c0,o0},
          member_eq_sound(row,MemberRow{c0,o0},heq))
      Equal.trans(Bool,mem_nat(member_obj(row),objs),mem_nat(o0,objs),True{},
        Equal.cong(Nat,Bool,o => mem_nat(o,objs),member_obj(row),o0,ho),hhead)
    case Inr{hrest}: rec(hrest)

def members_objects_known_at(+objs: List<&2,Nat>, +ms: List<&2,MemberRow>,
    +hok: {members_objects_known(objs,ms) == True{} : Bool},
    +row: MemberRow, +hmem: {mem_member(row,ms) == True{} : Bool}) ->
    {mem_nat(member_obj(row),objs) == True{} : Bool}:
  match ms:
    case []:
      Index.absurd({mem_nat(member_obj(row),objs) == True{} : Bool},Logic.false_true(hmem))
    case MemberRow{c0,o0} <> rest:
      members_objects_at_step(objs,row,c0,o0,rest,
        Lookup.and_left(mem_nat(o0,objs),members_objects_known(objs,rest),hok),
        Correctness.or_split(member_eq(row,MemberRow{c0,o0}),mem_member(row,rest),hmem),
        hr => members_objects_known_at(objs,rest,
          Lookup.and_right(mem_nat(o0,objs),members_objects_known(objs,rest),hok),
          row,hr))

def links_objects_at_step(+objs: List<&2,Nat>, +row: LinkRow,
    +c0: Nat, +s0: Nat, +d0: Nat, +rest: List<&2,LinkRow>,
    +hhead: {Bool.and(mem_nat(s0,objs),mem_nat(d0,objs)) == True{} : Bool},
    sp: Either<&2,&2,{link_eq(row,LinkRow{c0,s0,d0}) == True{} : Bool},
      {mem_link(row,rest) == True{} : Bool}>,
    rec: {mem_link(row,rest) == True{} : Bool} ->
      ({mem_nat(link_src(row),objs) == True{} : Bool} &
       {mem_nat(link_dst(row),objs) == True{} : Bool})) ->
    ({mem_nat(link_src(row),objs) == True{} : Bool} &
     {mem_nat(link_dst(row),objs) == True{} : Bool}):
  match sp:
    case Inl{heq}:
      +hrow: {row == LinkRow{c0,s0,d0} : LinkRow} = link_eq_sound(row,LinkRow{c0,s0,d0},heq)
      +hs: {link_src(row) == s0 : Nat} = Equal.cong(LinkRow,Nat,link_src,row,LinkRow{c0,s0,d0},hrow)
      +hd: {link_dst(row) == d0 : Nat} = Equal.cong(LinkRow,Nat,link_dst,row,LinkRow{c0,s0,d0},hrow)
      (Equal.trans(Bool,mem_nat(link_src(row),objs),mem_nat(s0,objs),True{},
         Equal.cong(Nat,Bool,s => mem_nat(s,objs),link_src(row),s0,hs),
         Lookup.and_left(mem_nat(s0,objs),mem_nat(d0,objs),hhead)),
       Equal.trans(Bool,mem_nat(link_dst(row),objs),mem_nat(d0,objs),True{},
         Equal.cong(Nat,Bool,d => mem_nat(d,objs),link_dst(row),d0,hd),
         Lookup.and_right(mem_nat(s0,objs),mem_nat(d0,objs),hhead)))
    case Inr{hrest}: rec(hrest)

def links_objects_known_at(+objs: List<&2,Nat>, +ls: List<&2,LinkRow>,
    +hok: {links_objects_known(objs,ls) == True{} : Bool},
    +row: LinkRow, +hmem: {mem_link(row,ls) == True{} : Bool}) ->
    ({mem_nat(link_src(row),objs) == True{} : Bool} &
     {mem_nat(link_dst(row),objs) == True{} : Bool}):
  match ls:
    case []:
      Index.absurd(
        {mem_nat(link_src(row),objs) == True{} : Bool} &
        {mem_nat(link_dst(row),objs) == True{} : Bool},
        Logic.false_true(hmem))
    case LinkRow{c0,s0,d0} <> rest:
      links_objects_at_step(objs,row,c0,s0,d0,rest,
        Lookup.and_left(Bool.and(mem_nat(s0,objs),mem_nat(d0,objs)),links_objects_known(objs,rest),hok),
        Correctness.or_split(link_eq(row,LinkRow{c0,s0,d0}),mem_link(row,rest),hmem),
        hr => links_objects_known_at(objs,rest,
          Lookup.and_right(Bool.and(mem_nat(s0,objs),mem_nat(d0,objs)),links_objects_known(objs,rest),hok),
          row,hr))

# Direct O(size) table decoding matching RawCandidate.decode.
def decode_head_row(+cls: Nat, +ms: List<&2,MemberRow>, +objs: List<&2,Nat>) ->
    Finite.Vec(Bool,List.length(&2,Nat,objs)):
  match objs:
    case []: Unit{}
    case obj <> rest:
      Finite.Cell{mem_member(MemberRow{cls,obj},ms),decode_head_row(cls,ms,rest)}

def get_decode_head_row(+cls: Nat, +ms: List<&2,MemberRow>, +objs: List<&2,Nat>,
    +x: Index.At(List.length(&2,Nat,objs))) ->
    {Finite.get(Bool,List.length(&2,Nat,objs),decode_head_row(cls,ms,objs),x) ==
     mem_member(MemberRow{cls,list_nth_idx(objs,x)},ms) : Bool}:
  match objs:
    case []:
      Index.absurd(
        {Finite.get(Bool,0n,decode_head_row(cls,ms,[]),x) ==
         mem_member(MemberRow{cls,list_nth_idx([],x)},ms) : Bool},x)
    case obj <> rest:
      match x:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{j}: get_decode_head_row(cls,ms,rest,j)

def decode_head_table(+n: Nat, +ids: Finite.Vec(Context.DeclId,n),
    +ms: List<&2,MemberRow>, +objs: List<&2,Nat>) ->
    Finite.Vec(Finite.Vec(Bool,List.length(&2,Nat,objs)),n):
  match n:
    case 0n: Unit{}
    case 1n+p:
      match ids:
        case Finite.Cell{id,rest}:
          Finite.Cell{decode_head_row(Context.decl_value(id),ms,objs),
            decode_head_table(p,rest,ms,objs)}

def get_decode_head_table(+n: Nat, +ids: Finite.Vec(Context.DeclId,n),
    +ms: List<&2,MemberRow>, +objs: List<&2,Nat>, +d: Index.At(n)) ->
    {Finite.get(Finite.Vec(Bool,List.length(&2,Nat,objs)),n,decode_head_table(n,ids,ms,objs),d) ==
     decode_head_row(Context.decl_value(Finite.get(Context.DeclId,n,ids,d)),ms,objs) :
     Finite.Vec(Bool,List.length(&2,Nat,objs))}:
  match n:
    case 0n:
      Index.absurd(
        {Finite.get(Finite.Vec(Bool,List.length(&2,Nat,objs)),0n,decode_head_table(0n,ids,ms,objs),d) ==
         decode_head_row(Context.decl_value(Finite.get(Context.DeclId,0n,ids,d)),ms,objs) :
         Finite.Vec(Bool,List.length(&2,Nat,objs))},d)
    case 1n+p:
      match ids:
        case Finite.Cell{id,rest}:
          match d:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{j}: get_decode_head_table(p,rest,ms,objs,j)

def decode_link_dst_row(+cls: Nat, +src: Nat, +ls: List<&2,LinkRow>, +dsts: List<&2,Nat>) ->
    Finite.Vec(Bool,List.length(&2,Nat,dsts)):
  match dsts:
    case []: Unit{}
    case dst <> rest:
      Finite.Cell{mem_link(LinkRow{cls,src,dst},ls),decode_link_dst_row(cls,src,ls,rest)}

def get_decode_link_dst_row(+cls: Nat, +src: Nat, +ls: List<&2,LinkRow>, +dsts: List<&2,Nat>,
    +t: Index.At(List.length(&2,Nat,dsts))) ->
    {Finite.get(Bool,List.length(&2,Nat,dsts),decode_link_dst_row(cls,src,ls,dsts),t) ==
     mem_link(LinkRow{cls,src,list_nth_idx(dsts,t)},ls) : Bool}:
  match dsts:
    case []:
      Index.absurd(
        {Finite.get(Bool,0n,decode_link_dst_row(cls,src,ls,[]),t) ==
         mem_link(LinkRow{cls,src,list_nth_idx([],t)},ls) : Bool},t)
    case dst <> rest:
      match t:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{j}: get_decode_link_dst_row(cls,src,ls,rest,j)

def decode_link_grid(+cls: Nat, +ls: List<&2,LinkRow>, +all_objs: List<&2,Nat>,
    +srcs: List<&2,Nat>) ->
    Finite.Vec(Finite.Vec(Bool,List.length(&2,Nat,all_objs)),List.length(&2,Nat,srcs)):
  match srcs:
    case []: Unit{}
    case src <> rest:
      Finite.Cell{decode_link_dst_row(cls,src,ls,all_objs),
        decode_link_grid(cls,ls,all_objs,rest)}

def get_decode_link_grid(+cls: Nat, +ls: List<&2,LinkRow>, +all_objs: List<&2,Nat>,
    +srcs: List<&2,Nat>, +s: Index.At(List.length(&2,Nat,srcs))) ->
    {Finite.get(Finite.Vec(Bool,List.length(&2,Nat,all_objs)),List.length(&2,Nat,srcs),
       decode_link_grid(cls,ls,all_objs,srcs),s) ==
     decode_link_dst_row(cls,list_nth_idx(srcs,s),ls,all_objs) :
     Finite.Vec(Bool,List.length(&2,Nat,all_objs))}:
  match srcs:
    case []:
      Index.absurd(
        {Finite.get(Finite.Vec(Bool,List.length(&2,Nat,all_objs)),0n,
           decode_link_grid(cls,ls,all_objs,[]),s) ==
         decode_link_dst_row(cls,list_nth_idx([],s),ls,all_objs) :
         Finite.Vec(Bool,List.length(&2,Nat,all_objs))},s)
    case src <> rest:
      match s:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{j}: get_decode_link_grid(cls,ls,all_objs,rest,j)

def decode_link_table(+n: Nat, +ids: Finite.Vec(Context.DeclId,n),
    +ls: List<&2,LinkRow>, +objs: List<&2,Nat>) ->
    Finite.Vec(Finite.Vec(Finite.Vec(Bool,List.length(&2,Nat,objs)),List.length(&2,Nat,objs)),n):
  match n:
    case 0n: Unit{}
    case 1n+p:
      match ids:
        case Finite.Cell{id,rest}:
          Finite.Cell{decode_link_grid(Context.decl_value(id),ls,objs,objs),
            decode_link_table(p,rest,ls,objs)}

def get_decode_link_table(+n: Nat, +ids: Finite.Vec(Context.DeclId,n),
    +ls: List<&2,LinkRow>, +objs: List<&2,Nat>, +d: Index.At(n)) ->
    {Finite.get(Finite.Vec(Finite.Vec(Bool,List.length(&2,Nat,objs)),List.length(&2,Nat,objs)),n,
       decode_link_table(n,ids,ls,objs),d) ==
     decode_link_grid(Context.decl_value(Finite.get(Context.DeclId,n,ids,d)),ls,objs,objs) :
     Finite.Vec(Finite.Vec(Bool,List.length(&2,Nat,objs)),List.length(&2,Nat,objs))}:
  match n:
    case 0n:
      Index.absurd(
        {Finite.get(Finite.Vec(Finite.Vec(Bool,List.length(&2,Nat,objs)),List.length(&2,Nat,objs)),0n,
           decode_link_table(0n,ids,ls,objs),d) ==
         decode_link_grid(Context.decl_value(Finite.get(Context.DeclId,0n,ids,d)),ls,objs,objs) :
         Finite.Vec(Finite.Vec(Bool,List.length(&2,Nat,objs)),List.length(&2,Nat,objs))},d)
    case 1n+p:
      match ids:
        case Finite.Cell{id,rest}:
          match d:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{j}: get_decode_link_table(p,rest,ls,objs,j)

# [impl->req~clafer-finite-checker~1]
def decode(+n: Nat, +m: Core.Core<n>, +r: RawCandidate,
    +hroot: {mem_nat(raw_root(r),raw_objects(r)) == True{} : Bool}) ->
    Candidate.Candidate<n,List.length(&2,Nat,raw_objects(r))>:
  Candidate.Candidate{
    idx_of_nat(raw_objects(r),raw_root(r),hroot),
    decode_head_table(n,Core.core_ids(n,m),raw_members(r),raw_objects(r)),
    decode_link_table(n,Core.core_ids(n,m),raw_containment(r),raw_objects(r)),
    decode_link_table(n,Core.core_ids(n,m),raw_references(r),raw_objects(r))
  }

def decode_irrel(+n: Nat, +m: Core.Core<n>, +r: RawCandidate,
    +h1: {mem_nat(raw_root(r),raw_objects(r)) == True{} : Bool},
    +h2: {mem_nat(raw_root(r),raw_objects(r)) == True{} : Bool}) ->
    {decode(n,m,r,h1) == decode(n,m,r,h2) :
     Candidate.Candidate<n,List.length(&2,Nat,raw_objects(r))>}:
  +size: Nat = List.length(&2,Nat,raw_objects(r))
  Equal.cong(Index.At(size),Candidate.Candidate<n,size>,
    rt => Candidate.Candidate{
      rt,
      decode_head_table(n,Core.core_ids(n,m),raw_members(r),raw_objects(r)),
      decode_link_table(n,Core.core_ids(n,m),raw_containment(r),raw_objects(r)),
      decode_link_table(n,Core.core_ids(n,m),raw_references(r),raw_objects(r))
    },
    idx_of_nat(raw_objects(r),raw_root(r),h1),
    idx_of_nat(raw_objects(r),raw_root(r),h2),
    idx_of_nat_irrel(raw_objects(r),raw_root(r),h1,h2))

def decode_head_bit_eq(+n: Nat, +m: Core.Core<n>, +r: RawCandidate,
    +hroot: {mem_nat(raw_root(r),raw_objects(r)) == True{} : Bool},
    +d: Index.At(n), +x: Index.At(List.length(&2,Nat,raw_objects(r)))) ->
    {Candidate.head_bit(n,List.length(&2,Nat,raw_objects(r)),decode(n,m,r,hroot),d,x) ==
     mem_member(MemberRow{decl_nat(n,m,d),list_nth_idx(raw_objects(r),x)},raw_members(r)) : Bool}:
  +objs: List<&2,Nat> = raw_objects(r)
  +size: Nat = List.length(&2,Nat,objs)
  Equal.trans(Bool,
    Candidate.head_bit(n,size,decode(n,m,r,hroot),d,x),
    Finite.get(Bool,size,decode_head_row(decl_nat(n,m,d),raw_members(r),objs),x),
    mem_member(MemberRow{decl_nat(n,m,d),list_nth_idx(objs,x)},raw_members(r)),
    Equal.cong(Finite.Vec(Bool,size),Bool,row => Finite.get(Bool,size,row,x),
      Candidate.head_row(n,size,decode(n,m,r,hroot),d),
      decode_head_row(decl_nat(n,m,d),raw_members(r),objs),
      get_decode_head_table(n,Core.core_ids(n,m),raw_members(r),objs,d)),
    get_decode_head_row(decl_nat(n,m,d),raw_members(r),objs,x))

def decode_contains_bit_eq(+n: Nat, +m: Core.Core<n>, +r: RawCandidate,
    +hroot: {mem_nat(raw_root(r),raw_objects(r)) == True{} : Bool},
    +d: Index.At(n),
    +p: Index.At(List.length(&2,Nat,raw_objects(r))),
    +x: Index.At(List.length(&2,Nat,raw_objects(r)))) ->
    {Candidate.contains_bit(n,List.length(&2,Nat,raw_objects(r)),decode(n,m,r,hroot),d,p,x) ==
     mem_link(LinkRow{decl_nat(n,m,d),list_nth_idx(raw_objects(r),p),
       list_nth_idx(raw_objects(r),x)},raw_containment(r)) : Bool}:
  +objs: List<&2,Nat> = raw_objects(r)
  +size: Nat = List.length(&2,Nat,objs)
  +cs: List<&2,LinkRow> = raw_containment(r)
  +grid_eq: {Candidate.contains_grid(n,size,decode(n,m,r,hroot),d) ==
      decode_link_grid(decl_nat(n,m,d),cs,objs,objs) : Finite.Vec(Finite.Vec(Bool,size),size)} =
    get_decode_link_table(n,Core.core_ids(n,m),cs,objs,d)
  +row_eq: {Candidate.contains_row(n,size,decode(n,m,r,hroot),d,p) ==
      decode_link_dst_row(decl_nat(n,m,d),list_nth_idx(objs,p),cs,objs) : Finite.Vec(Bool,size)} =
    Equal.trans(Finite.Vec(Bool,size),
      Candidate.contains_row(n,size,decode(n,m,r,hroot),d,p),
      Finite.get(Finite.Vec(Bool,size),size,decode_link_grid(decl_nat(n,m,d),cs,objs,objs),p),
      decode_link_dst_row(decl_nat(n,m,d),list_nth_idx(objs,p),cs,objs),
      Equal.cong(Finite.Vec(Finite.Vec(Bool,size),size),Finite.Vec(Bool,size),
        g => Finite.get(Finite.Vec(Bool,size),size,g,p),
        Candidate.contains_grid(n,size,decode(n,m,r,hroot),d),
        decode_link_grid(decl_nat(n,m,d),cs,objs,objs),grid_eq),
      get_decode_link_grid(decl_nat(n,m,d),cs,objs,objs,p))
  Equal.trans(Bool,
    Candidate.contains_bit(n,size,decode(n,m,r,hroot),d,p,x),
    Finite.get(Bool,size,decode_link_dst_row(decl_nat(n,m,d),list_nth_idx(objs,p),cs,objs),x),
    mem_link(LinkRow{decl_nat(n,m,d),list_nth_idx(objs,p),list_nth_idx(objs,x)},cs),
    Equal.cong(Finite.Vec(Bool,size),Bool,row => Finite.get(Bool,size,row,x),
      Candidate.contains_row(n,size,decode(n,m,r,hroot),d,p),
      decode_link_dst_row(decl_nat(n,m,d),list_nth_idx(objs,p),cs,objs),row_eq),
    get_decode_link_dst_row(decl_nat(n,m,d),list_nth_idx(objs,p),cs,objs,x))

def decode_deref_bit_eq(+n: Nat, +m: Core.Core<n>, +r: RawCandidate,
    +hroot: {mem_nat(raw_root(r),raw_objects(r)) == True{} : Bool},
    +d: Index.At(n),
    +x: Index.At(List.length(&2,Nat,raw_objects(r))),
    +t: Index.At(List.length(&2,Nat,raw_objects(r)))) ->
    {Candidate.deref_bit(n,List.length(&2,Nat,raw_objects(r)),decode(n,m,r,hroot),d,x,t) ==
     mem_link(LinkRow{decl_nat(n,m,d),list_nth_idx(raw_objects(r),x),
       list_nth_idx(raw_objects(r),t)},raw_references(r)) : Bool}:
  +objs: List<&2,Nat> = raw_objects(r)
  +size: Nat = List.length(&2,Nat,objs)
  +rs: List<&2,LinkRow> = raw_references(r)
  +grid_eq: {Candidate.deref_grid(n,size,decode(n,m,r,hroot),d) ==
      decode_link_grid(decl_nat(n,m,d),rs,objs,objs) : Finite.Vec(Finite.Vec(Bool,size),size)} =
    get_decode_link_table(n,Core.core_ids(n,m),rs,objs,d)
  +row_eq: {Candidate.deref_row(n,size,decode(n,m,r,hroot),d,x) ==
      decode_link_dst_row(decl_nat(n,m,d),list_nth_idx(objs,x),rs,objs) : Finite.Vec(Bool,size)} =
    Equal.trans(Finite.Vec(Bool,size),
      Candidate.deref_row(n,size,decode(n,m,r,hroot),d,x),
      Finite.get(Finite.Vec(Bool,size),size,decode_link_grid(decl_nat(n,m,d),rs,objs,objs),x),
      decode_link_dst_row(decl_nat(n,m,d),list_nth_idx(objs,x),rs,objs),
      Equal.cong(Finite.Vec(Finite.Vec(Bool,size),size),Finite.Vec(Bool,size),
        g => Finite.get(Finite.Vec(Bool,size),size,g,x),
        Candidate.deref_grid(n,size,decode(n,m,r,hroot),d),
        decode_link_grid(decl_nat(n,m,d),rs,objs,objs),grid_eq),
      get_decode_link_grid(decl_nat(n,m,d),rs,objs,objs,x))
  Equal.trans(Bool,
    Candidate.deref_bit(n,size,decode(n,m,r,hroot),d,x,t),
    Finite.get(Bool,size,decode_link_dst_row(decl_nat(n,m,d),list_nth_idx(objs,x),rs,objs),t),
    mem_link(LinkRow{decl_nat(n,m,d),list_nth_idx(objs,x),list_nth_idx(objs,t)},rs),
    Equal.cong(Finite.Vec(Bool,size),Bool,row => Finite.get(Bool,size,row,t),
      Candidate.deref_row(n,size,decode(n,m,r,hroot),d,x),
      decode_link_dst_row(decl_nat(n,m,d),list_nth_idx(objs,x),rs,objs),row_eq),
    get_decode_link_dst_row(decl_nat(n,m,d),list_nth_idx(objs,x),rs,objs,t))

# ============================================================================
# Section 4: Fixed 8-Step Priority Protocol Entrypoint (verify)
# ============================================================================

def verify_occ_branch(b: Bool) -> VerifyResult:
  match b:
    case True{}: Satisfies{}
    case False{}: Violates{}

def verify_typed_branch(+n: Nat, +size: Nat, +m: Core.Core<n>,
    +c: Candidate.Candidate<n,size>, typed_ok: Bool) -> VerifyResult:
  match typed_ok:
    case False{}: Malformed{IllTyped{}}
    case True{}: verify_occ_branch(Checker.check_occ(n,size,m,c))

def verify_step6(+n: Nat, +m: Core.Core<n>, +r: RawCandidate,
    +hroot: {mem_nat(raw_root(r),raw_objects(r)) == True{} : Bool}, ok: Bool) -> VerifyResult:
  match ok:
    case False{}: Malformed{DanglingObject{}}
    case True{}:
      +size: Nat = List.length(&2,Nat,raw_objects(r))
      +c: Candidate.Candidate<n,size> = decode(n,m,r,hroot)
      verify_typed_branch(n,size,m,c,Checker.check_typed(n,size,m,c))

def verify_step5(+n: Nat, +m: Core.Core<n>, +r: RawCandidate,
    +hroot: {mem_nat(raw_root(r),raw_objects(r)) == True{} : Bool}, ok: Bool) -> VerifyResult:
  match ok:
    case False{}: Malformed{UnknownClass{}}
    case True{}: verify_step6(n,m,r,hroot,all_objects_known(r))

def verify_step4(+n: Nat, +m: Core.Core<n>, +r: RawCandidate,
    +hroot: {mem_nat(raw_root(r),raw_objects(r)) == True{} : Bool}, ok: Bool) -> VerifyResult:
  match ok:
    case False{}: Malformed{DuplicateLink{}}
    case True{}: verify_step5(n,m,r,hroot,all_classes_known(n,m,r))

def verify_step3(+n: Nat, +m: Core.Core<n>, +r: RawCandidate,
    +hroot: {mem_nat(raw_root(r),raw_objects(r)) == True{} : Bool}, ok: Bool) -> VerifyResult:
  match ok:
    case False{}: Malformed{DuplicateMembership{}}
    case True{}:
      verify_step4(n,m,r,hroot,
        Bool.and(nodup_link(raw_containment(r)),nodup_link(raw_references(r))))

def verify_step2(+n: Nat, +m: Core.Core<n>, +r: RawCandidate,
    +b: Bool, hb: {mem_nat(raw_root(r),raw_objects(r)) == b : Bool}) -> VerifyResult:
  match b:
    case False{}: Malformed{MissingRoot{}}
    case True{}: verify_step3(n,m,r,hb,nodup_member(raw_members(r)))

def verify_step1(+n: Nat, +m: Core.Core<n>, +r: RawCandidate, ok: Bool) -> VerifyResult:
  match ok:
    case False{}: Malformed{DuplicateObject{}}
    case True{}: verify_step2(n,m,r,mem_nat(raw_root(r),raw_objects(r)),{==})

# [impl->req~clafer-finite-checker~1]
def verify(+n: Nat, +m: Core.Core<n>, +r: RawCandidate) -> VerifyResult:
  verify_step1(n,m,r,nodup_nat(raw_objects(r)))

# ============================================================================
# Section 5: TablesValid (9-Clause Serialization Validity)
# ============================================================================

# [impl->req~clafer-finite-checker~1]
type TablesValid<+n: Nat, +m: Core.Core<n>, +r: RawCandidate> is Data:
  TablesValid{
    +objects: {nodup_nat(raw_objects(r)) == True{} : Bool},
    +root: {mem_nat(raw_root(r),raw_objects(r)) == True{} : Bool},
    +members: {nodup_member(raw_members(r)) == True{} : Bool},
    +containment: {nodup_link(raw_containment(r)) == True{} : Bool},
    +references: {nodup_link(raw_references(r)) == True{} : Bool},
    +member_class: {members_classes_known(n,m,raw_members(r)) == True{} : Bool},
    +link_class: {Bool.and(links_classes_known(n,m,raw_containment(r)),
      links_classes_known(n,m,raw_references(r))) == True{} : Bool},
    +member_object: {members_objects_known(raw_objects(r),raw_members(r)) == True{} : Bool},
    +link_objects: {Bool.and(links_objects_known(raw_objects(r),raw_containment(r)),
      links_objects_known(raw_objects(r),raw_references(r))) == True{} : Bool}
  }

def tables_objects(-n: Nat, -m: Core.Core<n>, -r: RawCandidate, h: TablesValid<n,m,r>) ->
    {nodup_nat(raw_objects(r)) == True{} : Bool}:
  match h:
    case TablesValid{o,rt,ms,cs,rs,mc,lc,mo,lo}: o

def tables_root(-n: Nat, -m: Core.Core<n>, -r: RawCandidate, h: TablesValid<n,m,r>) ->
    {mem_nat(raw_root(r),raw_objects(r)) == True{} : Bool}:
  match h:
    case TablesValid{o,rt,ms,cs,rs,mc,lc,mo,lo}: rt

def tables_members(-n: Nat, -m: Core.Core<n>, -r: RawCandidate, h: TablesValid<n,m,r>) ->
    {nodup_member(raw_members(r)) == True{} : Bool}:
  match h:
    case TablesValid{o,rt,ms,cs,rs,mc,lc,mo,lo}: ms

def tables_containment(-n: Nat, -m: Core.Core<n>, -r: RawCandidate, h: TablesValid<n,m,r>) ->
    {nodup_link(raw_containment(r)) == True{} : Bool}:
  match h:
    case TablesValid{o,rt,ms,cs,rs,mc,lc,mo,lo}: cs

def tables_references(-n: Nat, -m: Core.Core<n>, -r: RawCandidate, h: TablesValid<n,m,r>) ->
    {nodup_link(raw_references(r)) == True{} : Bool}:
  match h:
    case TablesValid{o,rt,ms,cs,rs,mc,lc,mo,lo}: rs

def tables_member_class_ok(-n: Nat, -m: Core.Core<n>, -r: RawCandidate, h: TablesValid<n,m,r>) ->
    {members_classes_known(n,m,raw_members(r)) == True{} : Bool}:
  match h:
    case TablesValid{o,rt,ms,cs,rs,mc,lc,mo,lo}: mc

def tables_link_class_ok(-n: Nat, -m: Core.Core<n>, -r: RawCandidate, h: TablesValid<n,m,r>) ->
    {Bool.and(links_classes_known(n,m,raw_containment(r)),
      links_classes_known(n,m,raw_references(r))) == True{} : Bool}:
  match h:
    case TablesValid{o,rt,ms,cs,rs,mc,lc,mo,lo}: lc

def tables_member_object_ok(-n: Nat, -m: Core.Core<n>, -r: RawCandidate, h: TablesValid<n,m,r>) ->
    {members_objects_known(raw_objects(r),raw_members(r)) == True{} : Bool}:
  match h:
    case TablesValid{o,rt,ms,cs,rs,mc,lc,mo,lo}: mo

def tables_link_objects_ok(-n: Nat, -m: Core.Core<n>, -r: RawCandidate, h: TablesValid<n,m,r>) ->
    {Bool.and(links_objects_known(raw_objects(r),raw_containment(r)),
      links_objects_known(raw_objects(r),raw_references(r))) == True{} : Bool}:
  match h:
    case TablesValid{o,rt,ms,cs,rs,mc,lc,mo,lo}: lo

def tables_member_class(+n: Nat, +m: Core.Core<n>, +r: RawCandidate, +h: TablesValid<n,m,r>,
    +row: MemberRow, +hmem: {mem_member(row,raw_members(r)) == True{} : Bool}) ->
    (&d: Index.At(n) -> {decl_nat(n,m,d) == member_cls(row) : Nat}):
  has_decl_id_sound(n,Core.core_ids(n,m),member_cls(row),
    members_classes_known_at(n,m,raw_members(r),tables_member_class_ok(n,m,r,h),row,hmem))

def tables_link_class_split(+n: Nat, +m: Core.Core<n>, +r: RawCandidate, +h: TablesValid<n,m,r>,
    +row: LinkRow,
    sp: Either<&2,&2,{mem_link(row,raw_containment(r)) == True{} : Bool},
      {mem_link(row,raw_references(r)) == True{} : Bool}>) ->
    (&d: Index.At(n) -> {decl_nat(n,m,d) == link_cls(row) : Nat}):
  match sp:
    case Inl{hc}:
      has_decl_id_sound(n,Core.core_ids(n,m),link_cls(row),
        links_classes_known_at(n,m,raw_containment(r),
          Lookup.and_left(links_classes_known(n,m,raw_containment(r)),
            links_classes_known(n,m,raw_references(r)),tables_link_class_ok(n,m,r,h)),
          row,hc))
    case Inr{hr}:
      has_decl_id_sound(n,Core.core_ids(n,m),link_cls(row),
        links_classes_known_at(n,m,raw_references(r),
          Lookup.and_right(links_classes_known(n,m,raw_containment(r)),
            links_classes_known(n,m,raw_references(r)),tables_link_class_ok(n,m,r,h)),
          row,hr))

def tables_link_class(+n: Nat, +m: Core.Core<n>, +r: RawCandidate, +h: TablesValid<n,m,r>,
    +row: LinkRow,
    +hmem: {mem_link(row,List.append(&2,LinkRow,raw_containment(r),raw_references(r))) == True{} : Bool}) ->
    (&d: Index.At(n) -> {decl_nat(n,m,d) == link_cls(row) : Nat}):
  tables_link_class_split(n,m,r,h,row,
    mem_link_append_split(row,raw_containment(r),raw_references(r),hmem))

def tables_member_object(+n: Nat, +m: Core.Core<n>, +r: RawCandidate, +h: TablesValid<n,m,r>,
    +row: MemberRow, +hmem: {mem_member(row,raw_members(r)) == True{} : Bool}) ->
    {mem_nat(member_obj(row),raw_objects(r)) == True{} : Bool}:
  members_objects_known_at(raw_objects(r),raw_members(r),tables_member_object_ok(n,m,r,h),row,hmem)

def tables_link_objects_split(+n: Nat, +m: Core.Core<n>, +r: RawCandidate, +h: TablesValid<n,m,r>,
    +row: LinkRow,
    sp: Either<&2,&2,{mem_link(row,raw_containment(r)) == True{} : Bool},
      {mem_link(row,raw_references(r)) == True{} : Bool}>) ->
    ({mem_nat(link_src(row),raw_objects(r)) == True{} : Bool} &
     {mem_nat(link_dst(row),raw_objects(r)) == True{} : Bool}):
  match sp:
    case Inl{hc}:
      links_objects_known_at(raw_objects(r),raw_containment(r),
        Lookup.and_left(links_objects_known(raw_objects(r),raw_containment(r)),
          links_objects_known(raw_objects(r),raw_references(r)),tables_link_objects_ok(n,m,r,h)),
        row,hc)
    case Inr{hr}:
      links_objects_known_at(raw_objects(r),raw_references(r),
        Lookup.and_right(links_objects_known(raw_objects(r),raw_containment(r)),
          links_objects_known(raw_objects(r),raw_references(r)),tables_link_objects_ok(n,m,r,h)),
        row,hr)

def tables_link_objects(+n: Nat, +m: Core.Core<n>, +r: RawCandidate, +h: TablesValid<n,m,r>,
    +row: LinkRow,
    +hmem: {mem_link(row,List.append(&2,LinkRow,raw_containment(r),raw_references(r))) == True{} : Bool}) ->
    ({mem_nat(link_src(row),raw_objects(r)) == True{} : Bool} &
     {mem_nat(link_dst(row),raw_objects(r)) == True{} : Bool}):
  tables_link_objects_split(n,m,r,h,row,
    mem_link_append_split(row,raw_containment(r),raw_references(r),hmem))

# ============================================================================
# Section 6: All 22 Kernel-Checked Protocol Laws
# ============================================================================

# Law 1: decode_root
# [proof->req~clafer-finite-checker~1]
def decode_root(+n: Nat, +m: Core.Core<n>, +r: RawCandidate,
    +hroot: {mem_nat(raw_root(r),raw_objects(r)) == True{} : Bool}) ->
    {list_nth_idx(raw_objects(r),
       Candidate.cand_root(n,List.length(&2,Nat,raw_objects(r)),decode(n,m,r,hroot))) ==
     raw_root(r) : Nat}:
  list_nth_idx_of_nat(raw_objects(r),raw_root(r),hroot)

# Law 2: decode_members_to
# [proof->req~clafer-finite-checker~1]
def decode_members_to(+n: Nat, +m: Core.Core<n>, +r: RawCandidate,
    +hroot: {mem_nat(raw_root(r),raw_objects(r)) == True{} : Bool},
    +d: Index.At(n), +x: Index.At(List.length(&2,Nat,raw_objects(r))),
    mem: Structural.InHead(n,Index.At(List.length(&2,Nat,raw_objects(r))),
      Candidate.realize(n,List.length(&2,Nat,raw_objects(r)),decode(n,m,r,hroot)),d,x)) ->
    {mem_member(MemberRow{decl_nat(n,m,d),list_nth_idx(raw_objects(r),x)},raw_members(r)) ==
     True{} : Bool}:
  +size: Nat = List.length(&2,Nat,raw_objects(r))
  +c: Candidate.Candidate<n,size> = decode(n,m,r,hroot)
  Equal.trans(Bool,
    mem_member(MemberRow{decl_nat(n,m,d),list_nth_idx(raw_objects(r),x)},raw_members(r)),
    Candidate.head_bit(n,size,c,d,x),True{},
    Equal.sym(Bool,Candidate.head_bit(n,size,c,d,x),
      mem_member(MemberRow{decl_nat(n,m,d),list_nth_idx(raw_objects(r),x)},raw_members(r)),
      decode_head_bit_eq(n,m,r,hroot,d,x)),
    Candidate.in_head_to(n,size,c,d,x,mem))

# Law 3: decode_members_of
# [proof->req~clafer-finite-checker~1]
def decode_members_of(+n: Nat, +m: Core.Core<n>, +r: RawCandidate,
    +hroot: {mem_nat(raw_root(r),raw_objects(r)) == True{} : Bool},
    +d: Index.At(n), +x: Index.At(List.length(&2,Nat,raw_objects(r))),
    +hmem: {mem_member(MemberRow{decl_nat(n,m,d),list_nth_idx(raw_objects(r),x)},raw_members(r)) ==
      True{} : Bool}) ->
    Structural.InHead(n,Index.At(List.length(&2,Nat,raw_objects(r))),
      Candidate.realize(n,List.length(&2,Nat,raw_objects(r)),decode(n,m,r,hroot)),d,x):
  +size: Nat = List.length(&2,Nat,raw_objects(r))
  +c: Candidate.Candidate<n,size> = decode(n,m,r,hroot)
  Candidate.in_head_of(n,size,c,d,x,
    Equal.trans(Bool,Candidate.head_bit(n,size,c,d,x),
      mem_member(MemberRow{decl_nat(n,m,d),list_nth_idx(raw_objects(r),x)},raw_members(r)),
      True{},decode_head_bit_eq(n,m,r,hroot,d,x),hmem))

# Law 4: decode_containment_to
# [proof->req~clafer-finite-checker~1]
def decode_containment_to(+n: Nat, +m: Core.Core<n>, +r: RawCandidate,
    +hroot: {mem_nat(raw_root(r),raw_objects(r)) == True{} : Bool},
    +d: Index.At(n),
    +p: Index.At(List.length(&2,Nat,raw_objects(r))),
    +x: Index.At(List.length(&2,Nat,raw_objects(r))),
    mem: Structural.InContains(n,Index.At(List.length(&2,Nat,raw_objects(r))),
      Candidate.realize(n,List.length(&2,Nat,raw_objects(r)),decode(n,m,r,hroot)),d,p,x)) ->
    {mem_link(LinkRow{decl_nat(n,m,d),list_nth_idx(raw_objects(r),p),
      list_nth_idx(raw_objects(r),x)},raw_containment(r)) == True{} : Bool}:
  +size: Nat = List.length(&2,Nat,raw_objects(r))
  +c: Candidate.Candidate<n,size> = decode(n,m,r,hroot)
  Equal.trans(Bool,
    mem_link(LinkRow{decl_nat(n,m,d),list_nth_idx(raw_objects(r),p),
      list_nth_idx(raw_objects(r),x)},raw_containment(r)),
    Candidate.contains_bit(n,size,c,d,p,x),True{},
    Equal.sym(Bool,Candidate.contains_bit(n,size,c,d,p,x),
      mem_link(LinkRow{decl_nat(n,m,d),list_nth_idx(raw_objects(r),p),
        list_nth_idx(raw_objects(r),x)},raw_containment(r)),
      decode_contains_bit_eq(n,m,r,hroot,d,p,x)),
    Candidate.in_contains_to(n,size,c,d,p,x,mem))

# Law 5: decode_containment_of
# [proof->req~clafer-finite-checker~1]
def decode_containment_of(+n: Nat, +m: Core.Core<n>, +r: RawCandidate,
    +hroot: {mem_nat(raw_root(r),raw_objects(r)) == True{} : Bool},
    +d: Index.At(n),
    +p: Index.At(List.length(&2,Nat,raw_objects(r))),
    +x: Index.At(List.length(&2,Nat,raw_objects(r))),
    +hmem: {mem_link(LinkRow{decl_nat(n,m,d),list_nth_idx(raw_objects(r),p),
      list_nth_idx(raw_objects(r),x)},raw_containment(r)) == True{} : Bool}) ->
    Structural.InContains(n,Index.At(List.length(&2,Nat,raw_objects(r))),
      Candidate.realize(n,List.length(&2,Nat,raw_objects(r)),decode(n,m,r,hroot)),d,p,x):
  +size: Nat = List.length(&2,Nat,raw_objects(r))
  +c: Candidate.Candidate<n,size> = decode(n,m,r,hroot)
  Candidate.in_contains_of(n,size,c,d,p,x,
    Equal.trans(Bool,Candidate.contains_bit(n,size,c,d,p,x),
      mem_link(LinkRow{decl_nat(n,m,d),list_nth_idx(raw_objects(r),p),
        list_nth_idx(raw_objects(r),x)},raw_containment(r)),
      True{},decode_contains_bit_eq(n,m,r,hroot,d,p,x),hmem))

# Law 6: decode_references_to
# [proof->req~clafer-finite-checker~1]
def decode_references_to(+n: Nat, +m: Core.Core<n>, +r: RawCandidate,
    +hroot: {mem_nat(raw_root(r),raw_objects(r)) == True{} : Bool},
    +d: Index.At(n),
    +x: Index.At(List.length(&2,Nat,raw_objects(r))),
    +t: Index.At(List.length(&2,Nat,raw_objects(r))),
    mem: Structural.InDeref(n,Index.At(List.length(&2,Nat,raw_objects(r))),
      Candidate.realize(n,List.length(&2,Nat,raw_objects(r)),decode(n,m,r,hroot)),d,x,t)) ->
    {mem_link(LinkRow{decl_nat(n,m,d),list_nth_idx(raw_objects(r),x),
      list_nth_idx(raw_objects(r),t)},raw_references(r)) == True{} : Bool}:
  +size: Nat = List.length(&2,Nat,raw_objects(r))
  +c: Candidate.Candidate<n,size> = decode(n,m,r,hroot)
  Equal.trans(Bool,
    mem_link(LinkRow{decl_nat(n,m,d),list_nth_idx(raw_objects(r),x),
      list_nth_idx(raw_objects(r),t)},raw_references(r)),
    Candidate.deref_bit(n,size,c,d,x,t),True{},
    Equal.sym(Bool,Candidate.deref_bit(n,size,c,d,x,t),
      mem_link(LinkRow{decl_nat(n,m,d),list_nth_idx(raw_objects(r),x),
        list_nth_idx(raw_objects(r),t)},raw_references(r)),
      decode_deref_bit_eq(n,m,r,hroot,d,x,t)),
    Candidate.in_deref_to(n,size,c,d,x,t,mem))

# Law 7: decode_references_of
# [proof->req~clafer-finite-checker~1]
def decode_references_of(+n: Nat, +m: Core.Core<n>, +r: RawCandidate,
    +hroot: {mem_nat(raw_root(r),raw_objects(r)) == True{} : Bool},
    +d: Index.At(n),
    +x: Index.At(List.length(&2,Nat,raw_objects(r))),
    +t: Index.At(List.length(&2,Nat,raw_objects(r))),
    +hmem: {mem_link(LinkRow{decl_nat(n,m,d),list_nth_idx(raw_objects(r),x),
      list_nth_idx(raw_objects(r),t)},raw_references(r)) == True{} : Bool}) ->
    Structural.InDeref(n,Index.At(List.length(&2,Nat,raw_objects(r))),
      Candidate.realize(n,List.length(&2,Nat,raw_objects(r)),decode(n,m,r,hroot)),d,x,t):
  +size: Nat = List.length(&2,Nat,raw_objects(r))
  +c: Candidate.Candidate<n,size> = decode(n,m,r,hroot)
  Candidate.in_deref_of(n,size,c,d,x,t,
    Equal.trans(Bool,Candidate.deref_bit(n,size,c,d,x,t),
      mem_link(LinkRow{decl_nat(n,m,d),list_nth_idx(raw_objects(r),x),
        list_nth_idx(raw_objects(r),t)},raw_references(r)),
      True{},decode_deref_bit_eq(n,m,r,hroot,d,x,t),hmem))

# Law 8: object_labels_left
# [proof->req~clafer-finite-checker~1]
def object_labels_left(+n: Nat, +m: Core.Core<n>, +r: RawCandidate,
    +h: TablesValid<n,m,r>,
    +i: Index.At(List.length(&2,Nat,raw_objects(r)))) ->
    {idx_of_nat(raw_objects(r),list_nth_idx(raw_objects(r),i),
       mem_nat_at_idx(raw_objects(r),i)) == i :
     Index.At(List.length(&2,Nat,raw_objects(r)))}:
  idx_of_nat_list_nth(raw_objects(r),tables_objects(n,m,r,h),i,mem_nat_at_idx(raw_objects(r),i))

# Law 9: object_labels_right
# [proof->req~clafer-finite-checker~1]
def object_labels_right(+n: Nat, +m: Core.Core<n>, +r: RawCandidate,
    +h: TablesValid<n,m,r>,
    +x: Nat, +hx: {mem_nat(x,raw_objects(r)) == True{} : Bool}) ->
    {list_nth_idx(raw_objects(r),idx_of_nat(raw_objects(r),x,hx)) == x : Nat}:
  list_nth_idx_of_nat(raw_objects(r),x,hx)

# Law 10: member_row_preserved
def member_row_preserved_use(+n: Nat, +m: Core.Core<n>, +r: RawCandidate,
    +h: TablesValid<n,m,r>, +row: MemberRow,
    +hr: {mem_member(row,raw_members(r)) == True{} : Bool},
    wit_d: &d: Index.At(n) -> {decl_nat(n,m,d) == member_cls(row) : Nat}) ->
    (&d: Index.At(n) ->
      &x: Index.At(List.length(&2,Nat,raw_objects(r))) ->
        ({decl_nat(n,m,d) == member_cls(row) : Nat} &
         ({list_nth_idx(raw_objects(r),x) == member_obj(row) : Nat} &
          Structural.InHead(n,Index.At(List.length(&2,Nat,raw_objects(r))),
            Candidate.realize(n,List.length(&2,Nat,raw_objects(r)),
              decode(n,m,r,tables_root(n,m,r,h))),d,x)))):
  match wit_d:
    case (d,hd):
      +d: Index.At(n) = d
      +hd: {decl_nat(n,m,d) == member_cls(row) : Nat} = hd
      +hx_mem: {mem_nat(member_obj(row),raw_objects(r)) == True{} : Bool} =
        tables_member_object(n,m,r,h,row,hr)
      +x: Index.At(List.length(&2,Nat,raw_objects(r))) =
        idx_of_nat(raw_objects(r),member_obj(row),hx_mem)
      +hx: {list_nth_idx(raw_objects(r),x) == member_obj(row) : Nat} =
        object_labels_right(n,m,r,h,member_obj(row),hx_mem)
      +hrow_eq: {MemberRow{decl_nat(n,m,d),list_nth_idx(raw_objects(r),x)} == row : MemberRow} =
        Equal.trans(MemberRow,
          MemberRow{decl_nat(n,m,d),list_nth_idx(raw_objects(r),x)},
          MemberRow{member_cls(row),member_obj(row)},row,
          member_row_congr(decl_nat(n,m,d),member_cls(row),list_nth_idx(raw_objects(r),x),
            member_obj(row),hd,hx),
          member_row_eta(row))
      +hmem_dx: {mem_member(MemberRow{decl_nat(n,m,d),list_nth_idx(raw_objects(r),x)},
          raw_members(r)) == True{} : Bool} =
        Equal.trans(Bool,
          mem_member(MemberRow{decl_nat(n,m,d),list_nth_idx(raw_objects(r),x)},raw_members(r)),
          mem_member(row,raw_members(r)),True{},
          Equal.cong(MemberRow,Bool,z => mem_member(z,raw_members(r)),
            MemberRow{decl_nat(n,m,d),list_nth_idx(raw_objects(r),x)},row,hrow_eq),
          hr)
      (d,(x,(hd,(hx,decode_members_of(n,m,r,tables_root(n,m,r,h),d,x,hmem_dx)))))

# [proof->req~clafer-finite-checker~1]
def member_row_preserved(+n: Nat, +m: Core.Core<n>, +r: RawCandidate,
    +h: TablesValid<n,m,r>, +row: MemberRow,
    +hr: {mem_member(row,raw_members(r)) == True{} : Bool}) ->
    (&d: Index.At(n) ->
      &x: Index.At(List.length(&2,Nat,raw_objects(r))) ->
        ({decl_nat(n,m,d) == member_cls(row) : Nat} &
         ({list_nth_idx(raw_objects(r),x) == member_obj(row) : Nat} &
          Structural.InHead(n,Index.At(List.length(&2,Nat,raw_objects(r))),
            Candidate.realize(n,List.length(&2,Nat,raw_objects(r)),
              decode(n,m,r,tables_root(n,m,r,h))),d,x)))):
  member_row_preserved_use(n,m,r,h,row,hr,tables_member_class(n,m,r,h,row,hr))

# Law 11: link_row_indices
def link_row_indices_use(+n: Nat, +m: Core.Core<n>, +r: RawCandidate,
    +h: TablesValid<n,m,r>, +row: LinkRow,
    wit_d: &d: Index.At(n) -> {decl_nat(n,m,d) == link_cls(row) : Nat},
    objs: {mem_nat(link_src(row),raw_objects(r)) == True{} : Bool} &
      {mem_nat(link_dst(row),raw_objects(r)) == True{} : Bool}) ->
    (&d: Index.At(n) ->
      &x: Index.At(List.length(&2,Nat,raw_objects(r))) ->
      &y: Index.At(List.length(&2,Nat,raw_objects(r))) ->
        ({decl_nat(n,m,d) == link_cls(row) : Nat} &
         ({list_nth_idx(raw_objects(r),x) == link_src(row) : Nat} &
          {list_nth_idx(raw_objects(r),y) == link_dst(row) : Nat}))):
  match wit_d:
    case (d,hd):
      match objs:
        case (hx_mem,hy_mem):
          +hx_mem: {mem_nat(link_src(row),raw_objects(r)) == True{} : Bool} = hx_mem
          +hy_mem: {mem_nat(link_dst(row),raw_objects(r)) == True{} : Bool} = hy_mem
          +x: Index.At(List.length(&2,Nat,raw_objects(r))) =
            idx_of_nat(raw_objects(r),link_src(row),hx_mem)
          +y: Index.At(List.length(&2,Nat,raw_objects(r))) =
            idx_of_nat(raw_objects(r),link_dst(row),hy_mem)
          (d,(x,(y,(hd,
            (object_labels_right(n,m,r,h,link_src(row),hx_mem),
             object_labels_right(n,m,r,h,link_dst(row),hy_mem))))))

# [proof->req~clafer-finite-checker~1]
def link_row_indices(+n: Nat, +m: Core.Core<n>, +r: RawCandidate,
    +h: TablesValid<n,m,r>, +row: LinkRow,
    +hr: {mem_link(row,List.append(&2,LinkRow,raw_containment(r),raw_references(r))) == True{} : Bool}) ->
    (&d: Index.At(n) ->
      &x: Index.At(List.length(&2,Nat,raw_objects(r))) ->
      &y: Index.At(List.length(&2,Nat,raw_objects(r))) ->
        ({decl_nat(n,m,d) == link_cls(row) : Nat} &
         ({list_nth_idx(raw_objects(r),x) == link_src(row) : Nat} &
          {list_nth_idx(raw_objects(r),y) == link_dst(row) : Nat}))):
  link_row_indices_use(n,m,r,h,row,
    tables_link_class(n,m,r,h,row,hr),tables_link_objects(n,m,r,h,row,hr))

# Law 12: tuple_identity
# [proof->req~clafer-finite-checker~1]
def tuple_identity(+n: Nat, +m: Core.Core<n>, +wf: Core.WellFormed<n,m>,
    +r: RawCandidate, +h: TablesValid<n,m,r>,
    +d: Index.At(n), +e: Index.At(n),
    +p: Index.At(List.length(&2,Nat,raw_objects(r))),
    +x: Index.At(List.length(&2,Nat,raw_objects(r))),
    +q: Index.At(List.length(&2,Nat,raw_objects(r))),
    +y: Index.At(List.length(&2,Nat,raw_objects(r))),
    +he: {LinkRow{decl_nat(n,m,d),list_nth_idx(raw_objects(r),p),list_nth_idx(raw_objects(r),x)} ==
          LinkRow{decl_nat(n,m,e),list_nth_idx(raw_objects(r),q),list_nth_idx(raw_objects(r),y)} : LinkRow}) ->
    ({d == e : Index.At(n)} &
     ({p == q : Index.At(List.length(&2,Nat,raw_objects(r)))} &
      {x == y : Index.At(List.length(&2,Nat,raw_objects(r)))})):
  +objs: List<&2,Nat> = raw_objects(r)
  +hcls: {decl_nat(n,m,d) == decl_nat(n,m,e) : Nat} =
    Equal.cong(LinkRow,Nat,link_cls,
      LinkRow{decl_nat(n,m,d),list_nth_idx(objs,p),list_nth_idx(objs,x)},
      LinkRow{decl_nat(n,m,e),list_nth_idx(objs,q),list_nth_idx(objs,y)},he)
  +hsrc: {list_nth_idx(objs,p) == list_nth_idx(objs,q) : Nat} =
    Equal.cong(LinkRow,Nat,link_src,
      LinkRow{decl_nat(n,m,d),list_nth_idx(objs,p),list_nth_idx(objs,x)},
      LinkRow{decl_nat(n,m,e),list_nth_idx(objs,q),list_nth_idx(objs,y)},he)
  +hdst: {list_nth_idx(objs,x) == list_nth_idx(objs,y) : Nat} =
    Equal.cong(LinkRow,Nat,link_dst,
      LinkRow{decl_nat(n,m,d),list_nth_idx(objs,p),list_nth_idx(objs,x)},
      LinkRow{decl_nat(n,m,e),list_nth_idx(objs,q),list_nth_idx(objs,y)},he)
  (Core.wf_id_injective(n,m,wf,d,e,Facts.id_cong(Core.id_at(n,m,d),Core.id_at(n,m,e),hcls)),
   (nodup_nth_inj(objs,tables_objects(n,m,r,h),p,q,hsrc),
    nodup_nth_inj(objs,tables_objects(n,m,r,h),x,y,hdst)))

# Law 13: duplicate_objects_rejected
# [proof->req~clafer-finite-checker~1]
def duplicate_objects_rejected(+n: Nat, +m: Core.Core<n>, +r: RawCandidate,
    +h: {nodup_nat(raw_objects(r)) == False{} : Bool}) ->
    {verify(n,m,r) == Malformed{DuplicateObject{}} : VerifyResult}:
  Equal.cong(Bool,VerifyResult,b => verify_step1(n,m,r,b),nodup_nat(raw_objects(r)),False{},h)

# Law 14: missing_root_rejected
def verify_step2_false(+n: Nat, +m: Core.Core<n>, +r: RawCandidate,
    +hr: {mem_nat(raw_root(r),raw_objects(r)) == False{} : Bool},
    +b: Bool, hb: {mem_nat(raw_root(r),raw_objects(r)) == b : Bool}) ->
    {verify_step2(n,m,r,b,hb) == Malformed{MissingRoot{}} : VerifyResult}:
  match b:
    case False{}: {==}
    case True{}:
      Index.absurd({verify_step2(n,m,r,True{},hb) == Malformed{MissingRoot{}} : VerifyResult},
        Correctness.false_absurd(mem_nat(raw_root(r),raw_objects(r)),hr,hb))

# [proof->req~clafer-finite-checker~1]
def missing_root_rejected(+n: Nat, +m: Core.Core<n>, +r: RawCandidate,
    +hn: {nodup_nat(raw_objects(r)) == True{} : Bool},
    +hr: {mem_nat(raw_root(r),raw_objects(r)) == False{} : Bool}) ->
    {verify(n,m,r) == Malformed{MissingRoot{}} : VerifyResult}:
  Equal.trans(VerifyResult,
    verify(n,m,r),
    verify_step2(n,m,r,mem_nat(raw_root(r),raw_objects(r)),{==}),
    Malformed{MissingRoot{}},
    Equal.cong(Bool,VerifyResult,b => verify_step1(n,m,r,b),nodup_nat(raw_objects(r)),True{},hn),
    verify_step2_false(n,m,r,hr,mem_nat(raw_root(r),raw_objects(r)),{==}))

# Shared valid-tables prefix reduction for ill_typed_rejected and verify_valid.
def verify_step2_true(+n: Nat, +m: Core.Core<n>, +r: RawCandidate,
    +hroot: {mem_nat(raw_root(r),raw_objects(r)) == True{} : Bool},
    +b: Bool, hb: {mem_nat(raw_root(r),raw_objects(r)) == b : Bool}) ->
    (&hroot_int: {mem_nat(raw_root(r),raw_objects(r)) == True{} : Bool} ->
      {verify_step2(n,m,r,b,hb) ==
       verify_step3(n,m,r,hroot_int,nodup_member(raw_members(r))) : VerifyResult}):
  match b:
    case True{}: (hb,{==})
    case False{}:
      Index.absurd(
        &hroot_int: {mem_nat(raw_root(r),raw_objects(r)) == True{} : Bool} ->
          {verify_step2(n,m,r,False{},hb) ==
           verify_step3(n,m,r,hroot_int,nodup_member(raw_members(r))) : VerifyResult},
        Correctness.false_absurd(mem_nat(raw_root(r),raw_objects(r)),hb,hroot))

def verify_tables_valid_use(+n: Nat, +m: Core.Core<n>, +r: RawCandidate,
    +h: TablesValid<n,m,r>,
    step2: &hroot_int: {mem_nat(raw_root(r),raw_objects(r)) == True{} : Bool} ->
      {verify_step2(n,m,r,mem_nat(raw_root(r),raw_objects(r)),{==}) ==
       verify_step3(n,m,r,hroot_int,nodup_member(raw_members(r))) : VerifyResult}) ->
    {verify(n,m,r) ==
     verify_typed_branch(n,List.length(&2,Nat,raw_objects(r)),m,
       decode(n,m,r,tables_root(n,m,r,h)),
       Checker.check_typed(n,List.length(&2,Nat,raw_objects(r)),m,
         decode(n,m,r,tables_root(n,m,r,h)))) : VerifyResult}:
  match step2:
    case (hroot_int,h2):
      +hroot_int: {mem_nat(raw_root(r),raw_objects(r)) == True{} : Bool} = hroot_int
      +size: Nat = List.length(&2,Nat,raw_objects(r))
      +c_int: Candidate.Candidate<n,size> = decode(n,m,r,hroot_int)
      +c_ext: Candidate.Candidate<n,size> = decode(n,m,r,tables_root(n,m,r,h))
      +h1: {verify(n,m,r) == verify_step2(n,m,r,mem_nat(raw_root(r),raw_objects(r)),{==}) : VerifyResult} =
        Equal.cong(Bool,VerifyResult,b => verify_step1(n,m,r,b),
          nodup_nat(raw_objects(r)),True{},tables_objects(n,m,r,h))
      +h3: {verify_step3(n,m,r,hroot_int,nodup_member(raw_members(r))) ==
          verify_step4(n,m,r,hroot_int,
            Bool.and(nodup_link(raw_containment(r)),nodup_link(raw_references(r)))) : VerifyResult} =
        Equal.cong(Bool,VerifyResult,b => verify_step3(n,m,r,hroot_int,b),
          nodup_member(raw_members(r)),True{},tables_members(n,m,r,h))
      +h4_ok: {Bool.and(nodup_link(raw_containment(r)),nodup_link(raw_references(r))) == True{} : Bool} =
        Lookup.and_join(nodup_link(raw_containment(r)),nodup_link(raw_references(r)),
          tables_containment(n,m,r,h),tables_references(n,m,r,h))
      +h4: {verify_step4(n,m,r,hroot_int,
            Bool.and(nodup_link(raw_containment(r)),nodup_link(raw_references(r)))) ==
          verify_step5(n,m,r,hroot_int,all_classes_known(n,m,r)) : VerifyResult} =
        Equal.cong(Bool,VerifyResult,b => verify_step4(n,m,r,hroot_int,b),
          Bool.and(nodup_link(raw_containment(r)),nodup_link(raw_references(r))),True{},h4_ok)
      +h5_ok: {all_classes_known(n,m,r) == True{} : Bool} =
        Lookup.and_join(members_classes_known(n,m,raw_members(r)),
          Bool.and(links_classes_known(n,m,raw_containment(r)),
            links_classes_known(n,m,raw_references(r))),
          tables_member_class_ok(n,m,r,h),tables_link_class_ok(n,m,r,h))
      +h5: {verify_step5(n,m,r,hroot_int,all_classes_known(n,m,r)) ==
          verify_step6(n,m,r,hroot_int,all_objects_known(r)) : VerifyResult} =
        Equal.cong(Bool,VerifyResult,b => verify_step5(n,m,r,hroot_int,b),
          all_classes_known(n,m,r),True{},h5_ok)
      +h6_ok: {all_objects_known(r) == True{} : Bool} =
        Lookup.and_join(members_objects_known(raw_objects(r),raw_members(r)),
          Bool.and(links_objects_known(raw_objects(r),raw_containment(r)),
            links_objects_known(raw_objects(r),raw_references(r))),
          tables_member_object_ok(n,m,r,h),tables_link_objects_ok(n,m,r,h))
      +h6: {verify_step6(n,m,r,hroot_int,all_objects_known(r)) ==
          verify_typed_branch(n,size,m,c_int,Checker.check_typed(n,size,m,c_int)) : VerifyResult} =
        Equal.cong(Bool,VerifyResult,b => verify_step6(n,m,r,hroot_int,b),
          all_objects_known(r),True{},h6_ok)
      +hdec: {verify_typed_branch(n,size,m,c_int,Checker.check_typed(n,size,m,c_int)) ==
          verify_typed_branch(n,size,m,c_ext,Checker.check_typed(n,size,m,c_ext)) : VerifyResult} =
        Equal.cong(Candidate.Candidate<n,size>,VerifyResult,
          c => verify_typed_branch(n,size,m,c,Checker.check_typed(n,size,m,c)),
          c_int,c_ext,decode_irrel(n,m,r,hroot_int,tables_root(n,m,r,h)))
      Equal.trans(VerifyResult,verify(n,m,r),
        verify_step2(n,m,r,mem_nat(raw_root(r),raw_objects(r)),{==}),
        verify_typed_branch(n,size,m,c_ext,Checker.check_typed(n,size,m,c_ext)),
        h1,
        Equal.trans(VerifyResult,verify_step2(n,m,r,mem_nat(raw_root(r),raw_objects(r)),{==}),
          verify_step3(n,m,r,hroot_int,nodup_member(raw_members(r))),
          verify_typed_branch(n,size,m,c_ext,Checker.check_typed(n,size,m,c_ext)),
          h2,
          Equal.trans(VerifyResult,verify_step3(n,m,r,hroot_int,nodup_member(raw_members(r))),
            verify_step4(n,m,r,hroot_int,
              Bool.and(nodup_link(raw_containment(r)),nodup_link(raw_references(r)))),
            verify_typed_branch(n,size,m,c_ext,Checker.check_typed(n,size,m,c_ext)),
            h3,
            Equal.trans(VerifyResult,
              verify_step4(n,m,r,hroot_int,
                Bool.and(nodup_link(raw_containment(r)),nodup_link(raw_references(r)))),
              verify_step5(n,m,r,hroot_int,all_classes_known(n,m,r)),
              verify_typed_branch(n,size,m,c_ext,Checker.check_typed(n,size,m,c_ext)),
              h4,
              Equal.trans(VerifyResult,verify_step5(n,m,r,hroot_int,all_classes_known(n,m,r)),
                verify_step6(n,m,r,hroot_int,all_objects_known(r)),
                verify_typed_branch(n,size,m,c_ext,Checker.check_typed(n,size,m,c_ext)),
                h5,
                Equal.trans(VerifyResult,verify_step6(n,m,r,hroot_int,all_objects_known(r)),
                  verify_typed_branch(n,size,m,c_int,Checker.check_typed(n,size,m,c_int)),
                  verify_typed_branch(n,size,m,c_ext,Checker.check_typed(n,size,m,c_ext)),
                  h6,hdec))))))

def verify_tables_valid_to_decoded(+n: Nat, +m: Core.Core<n>, +r: RawCandidate,
    +h: TablesValid<n,m,r>) ->
    {verify(n,m,r) ==
     verify_typed_branch(n,List.length(&2,Nat,raw_objects(r)),m,
       decode(n,m,r,tables_root(n,m,r,h)),
       Checker.check_typed(n,List.length(&2,Nat,raw_objects(r)),m,
         decode(n,m,r,tables_root(n,m,r,h)))) : VerifyResult}:
  verify_tables_valid_use(n,m,r,h,
    verify_step2_true(n,m,r,tables_root(n,m,r,h),mem_nat(raw_root(r),raw_objects(r)),{==}))

# Law 15: ill_typed_rejected
# [proof->req~clafer-finite-checker~1]
def ill_typed_rejected(+n: Nat, +m: Core.Core<n>, +r: RawCandidate,
    +h: TablesValid<n,m,r>,
    ntyped: Structural.Typed(n,Index.At(List.length(&2,Nat,raw_objects(r))),m,
      Candidate.realize(n,List.length(&2,Nat,raw_objects(r)),
        decode(n,m,r,tables_root(n,m,r,h)))) -> Empty) ->
    {verify(n,m,r) == Malformed{IllTyped{}} : VerifyResult}:
  +size: Nat = List.length(&2,Nat,raw_objects(r))
  +c: Candidate.Candidate<n,size> = decode(n,m,r,tables_root(n,m,r,h))
  +ht_false: {Checker.check_typed(n,size,m,c) == False{} : Bool} =
    Correctness.bool_eq_false_of_not_true(Checker.check_typed(n,size,m,c),
      Checker.check_typed(n,size,m,c),{==},
      hok => ntyped(Correctness.check_typed_sound(n,size,m,c,hok)))
  Equal.trans(VerifyResult,verify(n,m,r),
    verify_typed_branch(n,size,m,c,Checker.check_typed(n,size,m,c)),
    Malformed{IllTyped{}},
    verify_tables_valid_to_decoded(n,m,r,h),
    Equal.cong(Bool,VerifyResult,b => verify_typed_branch(n,size,m,c,b),
      Checker.check_typed(n,size,m,c),False{},ht_false))

# Law 16: verify_valid
# [proof->req~clafer-finite-checker~1]
def verify_valid(+n: Nat, +m: Core.Core<n>, +r: RawCandidate,
    +h: TablesValid<n,m,r>,
    typed: Structural.Typed(n,Index.At(List.length(&2,Nat,raw_objects(r))),m,
      Candidate.realize(n,List.length(&2,Nat,raw_objects(r)),
        decode(n,m,r,tables_root(n,m,r,h))))) ->
    {verify(n,m,r) ==
     verify_occ_branch(Checker.check_occ(n,List.length(&2,Nat,raw_objects(r)),m,
       decode(n,m,r,tables_root(n,m,r,h)))) : VerifyResult}:
  +size: Nat = List.length(&2,Nat,raw_objects(r))
  +c: Candidate.Candidate<n,size> = decode(n,m,r,tables_root(n,m,r,h))
  Equal.trans(VerifyResult,verify(n,m,r),
    verify_typed_branch(n,size,m,c,Checker.check_typed(n,size,m,c)),
    verify_occ_branch(Checker.check_occ(n,size,m,c)),
    verify_tables_valid_to_decoded(n,m,r,h),
    Equal.cong(Bool,VerifyResult,b => verify_typed_branch(n,size,m,c,b),
      Checker.check_typed(n,size,m,c),True{},
      Correctness.check_typed_complete(n,size,m,c,typed)))

# Result discriminators
def IsSatisfies(res: VerifyResult) -> Type:
  match res:
    case Malformed{e}: Empty
    case Satisfies{}: Unit
    case Violates{}: Empty

def IsViolates(res: VerifyResult) -> Type:
  match res:
    case Malformed{e}: Empty
    case Satisfies{}: Empty
    case Violates{}: Unit

def malformed_not_satisfies(-err: InputError,
    eq: {Malformed{err} == Satisfies{} : VerifyResult}) -> Empty:
  %Equal.sym(VerifyResult,Malformed{err},Satisfies{},eq) : IsSatisfies(_)
  Unit{}

def violates_not_satisfies(eq: {Violates{} == Satisfies{} : VerifyResult}) -> Empty:
  %Equal.sym(VerifyResult,Violates{},Satisfies{},eq) : IsSatisfies(_)
  Unit{}

def satisfies_not_violates(eq: {Satisfies{} == Violates{} : VerifyResult}) -> Empty:
  %Equal.sym(VerifyResult,Satisfies{},Violates{},eq) : IsViolates(_)
  Unit{}

def verify_occ_satisfies(+b: Bool, h: {verify_occ_branch(b) == Satisfies{} : VerifyResult}) ->
    {b == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: Index.absurd({False{} == True{} : Bool},violates_not_satisfies(h))

def verify_occ_violates(+b: Bool, h: {verify_occ_branch(b) == Violates{} : VerifyResult}) ->
    {b == False{} : Bool}:
  match b:
    case False{}: {==}
    case True{}: Index.absurd({True{} == False{} : Bool},satisfies_not_violates(h))

# Law 17: verify_sound
# [proof->req~clafer-finite-checker~1]
def verify_sound(+n: Nat, +m: Core.Core<n>, +wf: Core.WellFormed<n,m>, +sup: Core.Supported<n,m>,
    +r: RawCandidate, +h: TablesValid<n,m,r>,
    typed: Structural.Typed(n,Index.At(List.length(&2,Nat,raw_objects(r))),m,
      Candidate.realize(n,List.length(&2,Nat,raw_objects(r)),
        decode(n,m,r,tables_root(n,m,r,h)))),
    +hver: {verify(n,m,r) == Satisfies{} : VerifyResult}) ->
    Structural.StructuralSatisfies<n,Index.At(List.length(&2,Nat,raw_objects(r))),m,
      Candidate.realize(n,List.length(&2,Nat,raw_objects(r)),
        decode(n,m,r,tables_root(n,m,r,h)))>:
  +size: Nat = List.length(&2,Nat,raw_objects(r))
  +c: Candidate.Candidate<n,size> = decode(n,m,r,tables_root(n,m,r,h))
  +hocc: {Checker.check_occ(n,size,m,c) == True{} : Bool} =
    verify_occ_satisfies(Checker.check_occ(n,size,m,c),
      Equal.trans(VerifyResult,verify_occ_branch(Checker.check_occ(n,size,m,c)),
        verify(n,m,r),Satisfies{},
        Equal.sym(VerifyResult,verify(n,m,r),verify_occ_branch(Checker.check_occ(n,size,m,c)),
          verify_valid(n,m,r,h,typed)),
        hver))
  Correctness.checks_sound(n,size,m,c,hocc)

# Law 18: verify_complete
# [proof->req~clafer-finite-checker~1]
def verify_complete(+n: Nat, +m: Core.Core<n>, +wf: Core.WellFormed<n,m>, +sup: Core.Supported<n,m>,
    +r: RawCandidate, +h: TablesValid<n,m,r>,
    typed: Structural.Typed(n,Index.At(List.length(&2,Nat,raw_objects(r))),m,
      Candidate.realize(n,List.length(&2,Nat,raw_objects(r)),
        decode(n,m,r,tables_root(n,m,r,h)))),
    sat: Structural.StructuralSatisfies<n,Index.At(List.length(&2,Nat,raw_objects(r))),m,
      Candidate.realize(n,List.length(&2,Nat,raw_objects(r)),
        decode(n,m,r,tables_root(n,m,r,h)))>) ->
    {verify(n,m,r) == Satisfies{} : VerifyResult}:
  +size: Nat = List.length(&2,Nat,raw_objects(r))
  +c: Candidate.Candidate<n,size> = decode(n,m,r,tables_root(n,m,r,h))
  Equal.trans(VerifyResult,verify(n,m,r),verify_occ_branch(Checker.check_occ(n,size,m,c)),Satisfies{},
    verify_valid(n,m,r,h,typed),
    Equal.cong(Bool,VerifyResult,verify_occ_branch,Checker.check_occ(n,size,m,c),True{},
      Correctness.checks_complete(n,size,m,c,sat)))

# Law 19: verify_violation_sound
# [proof->req~clafer-finite-checker~1]
def verify_violation_sound(+n: Nat, +m: Core.Core<n>, +wf: Core.WellFormed<n,m>, +sup: Core.Supported<n,m>,
    +r: RawCandidate, +h: TablesValid<n,m,r>,
    typed: Structural.Typed(n,Index.At(List.length(&2,Nat,raw_objects(r))),m,
      Candidate.realize(n,List.length(&2,Nat,raw_objects(r)),
        decode(n,m,r,tables_root(n,m,r,h)))),
    +hver: {verify(n,m,r) == Violates{} : VerifyResult},
    sat: Structural.StructuralSatisfies<n,Index.At(List.length(&2,Nat,raw_objects(r))),m,
      Candidate.realize(n,List.length(&2,Nat,raw_objects(r)),
        decode(n,m,r,tables_root(n,m,r,h)))>) -> Empty:
  +size: Nat = List.length(&2,Nat,raw_objects(r))
  +c: Candidate.Candidate<n,size> = decode(n,m,r,tables_root(n,m,r,h))
  +hf: {Checker.check_occ(n,size,m,c) == False{} : Bool} =
    verify_occ_violates(Checker.check_occ(n,size,m,c),
      Equal.trans(VerifyResult,verify_occ_branch(Checker.check_occ(n,size,m,c)),
        verify(n,m,r),Violates{},
        Equal.sym(VerifyResult,verify(n,m,r),verify_occ_branch(Checker.check_occ(n,size,m,c)),
          verify_valid(n,m,r,h,typed)),
        hver))
  Correctness.false_absurd(Checker.check_occ(n,size,m,c),hf,
    Correctness.checks_complete(n,size,m,c,sat))

# Law 20: verify_violation_complete
# [proof->req~clafer-finite-checker~1]
def verify_violation_complete(+n: Nat, +m: Core.Core<n>, +wf: Core.WellFormed<n,m>, +sup: Core.Supported<n,m>,
    +r: RawCandidate, +h: TablesValid<n,m,r>,
    typed: Structural.Typed(n,Index.At(List.length(&2,Nat,raw_objects(r))),m,
      Candidate.realize(n,List.length(&2,Nat,raw_objects(r)),
        decode(n,m,r,tables_root(n,m,r,h)))),
    nsat: Structural.StructuralSatisfies<n,Index.At(List.length(&2,Nat,raw_objects(r))),m,
      Candidate.realize(n,List.length(&2,Nat,raw_objects(r)),
        decode(n,m,r,tables_root(n,m,r,h)))> -> Empty) ->
    {verify(n,m,r) == Violates{} : VerifyResult}:
  +size: Nat = List.length(&2,Nat,raw_objects(r))
  +c: Candidate.Candidate<n,size> = decode(n,m,r,tables_root(n,m,r,h))
  +hf: {Checker.check_occ(n,size,m,c) == False{} : Bool} =
    Correctness.bool_eq_false_of_not_true(Checker.check_occ(n,size,m,c),
      Checker.check_occ(n,size,m,c),{==},
      hok => nsat(Correctness.checks_sound(n,size,m,c,hok)))
  Equal.trans(VerifyResult,verify(n,m,r),verify_occ_branch(Checker.check_occ(n,size,m,c)),Violates{},
    verify_valid(n,m,r,h,typed),
    Equal.cong(Bool,VerifyResult,verify_occ_branch,Checker.check_occ(n,size,m,c),False{},hf))

# Law 21: success_tables_valid
def verify_step1_sat(+n: Nat, +m: Core.Core<n>, +r: RawCandidate, +ok: Bool,
    h: {verify_step1(n,m,r,ok) == Satisfies{} : VerifyResult}) ->
    ({ok == True{} : Bool} &
     {verify_step2(n,m,r,mem_nat(raw_root(r),raw_objects(r)),{==}) == Satisfies{} : VerifyResult}):
  match ok:
    case True{}: ({==},h)
    case False{}:
      Index.absurd(
        {False{} == True{} : Bool} &
        {verify_step2(n,m,r,mem_nat(raw_root(r),raw_objects(r)),{==}) == Satisfies{} : VerifyResult},
        malformed_not_satisfies(DuplicateObject{},h))

def verify_step2_sat(+n: Nat, +m: Core.Core<n>, +r: RawCandidate,
    +b: Bool, hb: {mem_nat(raw_root(r),raw_objects(r)) == b : Bool},
    h: {verify_step2(n,m,r,b,hb) == Satisfies{} : VerifyResult}) ->
    (&hroot: {mem_nat(raw_root(r),raw_objects(r)) == True{} : Bool} ->
      {verify_step3(n,m,r,hroot,nodup_member(raw_members(r))) == Satisfies{} : VerifyResult}):
  match b:
    case True{}: (hb,h)
    case False{}:
      Index.absurd(
        &hroot: {mem_nat(raw_root(r),raw_objects(r)) == True{} : Bool} ->
          {verify_step3(n,m,r,hroot,nodup_member(raw_members(r))) == Satisfies{} : VerifyResult},
        malformed_not_satisfies(MissingRoot{},h))

def verify_step3_sat(+n: Nat, +m: Core.Core<n>, +r: RawCandidate,
    +hroot: {mem_nat(raw_root(r),raw_objects(r)) == True{} : Bool}, +ok: Bool,
    h: {verify_step3(n,m,r,hroot,ok) == Satisfies{} : VerifyResult}) ->
    ({ok == True{} : Bool} &
     {verify_step4(n,m,r,hroot,
        Bool.and(nodup_link(raw_containment(r)),nodup_link(raw_references(r)))) ==
      Satisfies{} : VerifyResult}):
  match ok:
    case True{}: ({==},h)
    case False{}:
      Index.absurd(
        {False{} == True{} : Bool} &
        {verify_step4(n,m,r,hroot,
           Bool.and(nodup_link(raw_containment(r)),nodup_link(raw_references(r)))) ==
         Satisfies{} : VerifyResult},
        malformed_not_satisfies(DuplicateMembership{},h))

def verify_step4_sat(+n: Nat, +m: Core.Core<n>, +r: RawCandidate,
    +hroot: {mem_nat(raw_root(r),raw_objects(r)) == True{} : Bool}, +ok: Bool,
    h: {verify_step4(n,m,r,hroot,ok) == Satisfies{} : VerifyResult}) ->
    ({ok == True{} : Bool} &
     {verify_step5(n,m,r,hroot,all_classes_known(n,m,r)) == Satisfies{} : VerifyResult}):
  match ok:
    case True{}: ({==},h)
    case False{}:
      Index.absurd(
        {False{} == True{} : Bool} &
        {verify_step5(n,m,r,hroot,all_classes_known(n,m,r)) == Satisfies{} : VerifyResult},
        malformed_not_satisfies(DuplicateLink{},h))

def verify_step5_sat(+n: Nat, +m: Core.Core<n>, +r: RawCandidate,
    +hroot: {mem_nat(raw_root(r),raw_objects(r)) == True{} : Bool}, +ok: Bool,
    h: {verify_step5(n,m,r,hroot,ok) == Satisfies{} : VerifyResult}) ->
    ({ok == True{} : Bool} &
     {verify_step6(n,m,r,hroot,all_objects_known(r)) == Satisfies{} : VerifyResult}):
  match ok:
    case True{}: ({==},h)
    case False{}:
      Index.absurd(
        {False{} == True{} : Bool} &
        {verify_step6(n,m,r,hroot,all_objects_known(r)) == Satisfies{} : VerifyResult},
        malformed_not_satisfies(UnknownClass{},h))

def verify_step6_sat(+n: Nat, +m: Core.Core<n>, +r: RawCandidate,
    +hroot: {mem_nat(raw_root(r),raw_objects(r)) == True{} : Bool}, +ok: Bool,
    h: {verify_step6(n,m,r,hroot,ok) == Satisfies{} : VerifyResult}) ->
    {ok == True{} : Bool}:
  match ok:
    case True{}: {==}
    case False{}:
      Index.absurd({False{} == True{} : Bool},malformed_not_satisfies(DanglingObject{},h))

def success_tables_valid_5(+n: Nat, +m: Core.Core<n>, +r: RawCandidate,
    +h_objs: {nodup_nat(raw_objects(r)) == True{} : Bool},
    +hroot: {mem_nat(raw_root(r),raw_objects(r)) == True{} : Bool},
    +h_mem: {nodup_member(raw_members(r)) == True{} : Bool},
    +h_links: {Bool.and(nodup_link(raw_containment(r)),nodup_link(raw_references(r))) == True{} : Bool},
    s5: {all_classes_known(n,m,r) == True{} : Bool} &
      {verify_step6(n,m,r,hroot,all_objects_known(r)) == Satisfies{} : VerifyResult}) ->
    TablesValid<n,m,r>:
  match s5:
    case (h_cls,hs6):
      +h_cls: {all_classes_known(n,m,r) == True{} : Bool} = h_cls
      +h_obj: {all_objects_known(r) == True{} : Bool} =
        verify_step6_sat(n,m,r,hroot,all_objects_known(r),hs6)
      TablesValid{
        h_objs,
        hroot,
        h_mem,
        Lookup.and_left(nodup_link(raw_containment(r)),nodup_link(raw_references(r)),h_links),
        Lookup.and_right(nodup_link(raw_containment(r)),nodup_link(raw_references(r)),h_links),
        Lookup.and_left(members_classes_known(n,m,raw_members(r)),
          Bool.and(links_classes_known(n,m,raw_containment(r)),
            links_classes_known(n,m,raw_references(r))),h_cls),
        Lookup.and_right(members_classes_known(n,m,raw_members(r)),
          Bool.and(links_classes_known(n,m,raw_containment(r)),
            links_classes_known(n,m,raw_references(r))),h_cls),
        Lookup.and_left(members_objects_known(raw_objects(r),raw_members(r)),
          Bool.and(links_objects_known(raw_objects(r),raw_containment(r)),
            links_objects_known(raw_objects(r),raw_references(r))),h_obj),
        Lookup.and_right(members_objects_known(raw_objects(r),raw_members(r)),
          Bool.and(links_objects_known(raw_objects(r),raw_containment(r)),
            links_objects_known(raw_objects(r),raw_references(r))),h_obj)
      }

def success_tables_valid_4(+n: Nat, +m: Core.Core<n>, +r: RawCandidate,
    +h_objs: {nodup_nat(raw_objects(r)) == True{} : Bool},
    +hroot: {mem_nat(raw_root(r),raw_objects(r)) == True{} : Bool},
    +h_mem: {nodup_member(raw_members(r)) == True{} : Bool},
    s4: {Bool.and(nodup_link(raw_containment(r)),nodup_link(raw_references(r))) == True{} : Bool} &
      {verify_step5(n,m,r,hroot,all_classes_known(n,m,r)) == Satisfies{} : VerifyResult}) ->
    TablesValid<n,m,r>:
  match s4:
    case (h_links,hs5):
      success_tables_valid_5(n,m,r,h_objs,hroot,h_mem,h_links,
        verify_step5_sat(n,m,r,hroot,all_classes_known(n,m,r),hs5))

def success_tables_valid_3(+n: Nat, +m: Core.Core<n>, +r: RawCandidate,
    +h_objs: {nodup_nat(raw_objects(r)) == True{} : Bool},
    +hroot: {mem_nat(raw_root(r),raw_objects(r)) == True{} : Bool},
    s3: {nodup_member(raw_members(r)) == True{} : Bool} &
      {verify_step4(n,m,r,hroot,
         Bool.and(nodup_link(raw_containment(r)),nodup_link(raw_references(r)))) ==
       Satisfies{} : VerifyResult}) ->
    TablesValid<n,m,r>:
  match s3:
    case (h_mem,hs4):
      success_tables_valid_4(n,m,r,h_objs,hroot,h_mem,
        verify_step4_sat(n,m,r,hroot,
          Bool.and(nodup_link(raw_containment(r)),nodup_link(raw_references(r))),hs4))

def success_tables_valid_2(+n: Nat, +m: Core.Core<n>, +r: RawCandidate,
    +h_objs: {nodup_nat(raw_objects(r)) == True{} : Bool},
    s2: &hroot: {mem_nat(raw_root(r),raw_objects(r)) == True{} : Bool} ->
      {verify_step3(n,m,r,hroot,nodup_member(raw_members(r))) == Satisfies{} : VerifyResult}) ->
    TablesValid<n,m,r>:
  match s2:
    case (hroot,hs3):
      +hroot: {mem_nat(raw_root(r),raw_objects(r)) == True{} : Bool} = hroot
      success_tables_valid_3(n,m,r,h_objs,hroot,
        verify_step3_sat(n,m,r,hroot,nodup_member(raw_members(r)),hs3))

def success_tables_valid_1(+n: Nat, +m: Core.Core<n>, +r: RawCandidate,
    s1: {nodup_nat(raw_objects(r)) == True{} : Bool} &
      {verify_step2(n,m,r,mem_nat(raw_root(r),raw_objects(r)),{==}) == Satisfies{} : VerifyResult}) ->
    TablesValid<n,m,r>:
  match s1:
    case (h_objs,hs2):
      success_tables_valid_2(n,m,r,h_objs,
        verify_step2_sat(n,m,r,mem_nat(raw_root(r),raw_objects(r)),{==},hs2))

# [proof->req~clafer-finite-checker~1]
def success_tables_valid(+n: Nat, +m: Core.Core<n>, +r: RawCandidate,
    +h: {verify(n,m,r) == Satisfies{} : VerifyResult}) ->
    TablesValid<n,m,r>:
  success_tables_valid_1(n,m,r,verify_step1_sat(n,m,r,nodup_nat(raw_objects(r)),h))

# Law 22: malformed_tables_rejected
# [proof->req~clafer-finite-checker~1]
def malformed_tables_rejected(+n: Nat, +m: Core.Core<n>, +r: RawCandidate,
    nh: TablesValid<n,m,r> -> Empty,
    +hs: {verify(n,m,r) == Satisfies{} : VerifyResult}) -> Empty:
  nh(success_tables_valid(n,m,r,hs))
