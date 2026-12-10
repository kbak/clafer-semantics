import Base
import ../structural_semantics/Core.bend as EffCore
import ../structural_semantics/Structural.bend as Structural
import ../structural_semantics/Interpret.bend as Interpret
import ../structural_semantics/Bridge.bend as Bridge
import ../compile_groups/Support.bend as GroupSupport
import ../compile_structure/Family.bend as CompileFamily
import ../syntax/Traversal.bend as Traversal
import ../validity/Occurrence.bend as Occurrence
import ../mcs_family/Family.bend as Family
import ../mcs_family/Occurrence.bend as FamOcc
import ../mcs_family/Roles.bend as Roles
import ../mcs_family/Canonical.bend as Canonical
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../../FormalCD/disciplines/Envelope.bend as Envelope
import ../../FormalCD/disciplines/FormulaSatisfaction.bend as FormulaSatisfaction
import ../../FormalCD/canonical_reflection/KeyCast.bend as KeyCast
import ../../FormalCD/canonical_reflection/KeyAdmission.bend as KeyAdmission
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Binding.bend as Ambient
import ../../DPGraph/admitted/Pair.bend as Pair
import ../../DPGraph/coverage/Family.bend as CovFamily
import ../../DPGraph/coverage/Meaning.bend as Coverage
import ../../DPGraph/inclusion/Ambient.bend as IncAmbient
import ../../DPGraph/interpretation/Packet.bend as Packet
import ../../DPGraph/interpretation/Dispatch.bend as Dispatch
import ../../DPGraph/interpretation/Concrete.bend as Concrete
import ../../DPGraph/interpretation/Witness.bend as Witness
import ../../DPGraph/multiplicity/Finite.bend as Finite
import ../../DPGraph/navigation/InclusionNormalization.bend as InclNorm
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Semantics.bend as Semantics
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/span/Span.bend as Raw

# SoSyM §5.5, §6.2.3–5, B.4–B.5 (Clafer.Compile.Realization lines 1–82):
# constructive direct-subtype fan enumeration, canonical-role fan bindings,
# built-in cover/disjoint formulas, and semantic correspondence over both
# EffCore.Core<n> and CompileFamily.family_code(ast, rf).

# ============================================================================
# Section 1: Constructive Direct-Subtype Enumeration
# ============================================================================

# [impl->req~clafer-compile-realization~1]
type Subtype<-n: Nat, -fam: Family.Code<Index.At(n)>, -d: Index.At(n)> is Data:
  Subtype{+decl: Index.At(n), +edge: Family.SuperAt(Index.At(n),fam,decl,Some{d})}

def subtype_decl(+n: Nat, -fam: Family.Code<Index.At(n)>, -d: Index.At(n), st: Subtype<n,fam,d>) -> Index.At(n):
  match st:
    case Subtype{decl,edge}: decl

def subtype_edge(+n: Nat, -fam: Family.Code<Index.At(n)>, -d: Index.At(n), +st: Subtype<n,fam,d>) ->
    Family.SuperAt(Index.At(n),fam,subtype_decl(n,fam,d,st),Some{d}):
  match st:
    case Subtype{decl,edge}: edge

def with_subtype(+n: Nat, +fam: Family.Code<Index.At(n)>, +d: Index.At(n),
    -R: Subtype<n,fam,d> -> Type, +st: Subtype<n,fam,d>,
    k: @+c: Index.At(n) -> @+edge: Family.SuperAt(Index.At(n),fam,c,Some{d}) -> R(Subtype{c,edge})) -> R(st):
  match st:
    case Subtype{c,edge}: k(c,edge)

def super_at_cast(+n: Nat, +fam: Family.Code<Index.At(n)>, +c: Index.At(n),
    -s1: Maybe<&2,Index.At(n)>, -s2: Maybe<&2,Index.At(n)>, hs: {s1 == s2 : Maybe<&2,Index.At(n)>},
    h1: Family.SuperAt(Index.At(n),fam,c,s1)) -> Family.SuperAt(Index.At(n),fam,c,s2):
  match fam:
    case Family.Code{root,Fn.Code{lookup}}: Equal.trans(Maybe<&2,Index.At(n)>,Family.super(Index.At(n),lookup(c)),s1,s2,h1,hs)

def super_at_unique(+n: Nat, +fam: Family.Code<Index.At(n)>,
    +c1: Index.At(n), +c2: Index.At(n), +hc: {c1 == c2 : Index.At(n)},
    -s1: Maybe<&2,Index.At(n)>, -s2: Maybe<&2,Index.At(n)>,
    h1: Family.SuperAt(Index.At(n),fam,c1,s1), h2: Family.SuperAt(Index.At(n),fam,c2,s2)) ->
    {s1 == s2 : Maybe<&2,Index.At(n)>}:
  match fam:
    case Family.Code{root,Fn.Code{lookup}}:
      Equal.trans(Maybe<&2,Index.At(n)>,s1,Family.super(Index.At(n),lookup(c1)),s2,
        Equal.sym(Maybe<&2,Index.At(n)>,Family.super(Index.At(n),lookup(c1)),s1,h1),
        Equal.trans(Maybe<&2,Index.At(n)>,Family.super(Index.At(n),lookup(c1)),Family.super(Index.At(n),lookup(c2)),s2,
          Equal.cong(Index.At(n),Maybe<&2,Index.At(n)>,z => Family.super(Index.At(n),lookup(z)),c1,c2,hc),h2))

type SuperEntry<-n: Nat, -fam: Family.Code<Index.At(n)>, -c: Index.At(n)> is Data:
  SuperEntry{+sup: Maybe<&2,Index.At(n)>, +eq: Family.SuperAt(Index.At(n),fam,c,sup)}

def SuperEntries(+n: Nat, -fam: Family.Code<Index.At(n)>, +k: Nat, +cs: Finite.Vec(Index.At(n),k)) -> Data:
  match k:
    case 0n: Unit
    case 1n+p:
      match cs:
        case Finite.Cell{c,rest}: Finite.Cell<SuperEntry<n,fam,c>,SuperEntries(n,fam,p,rest)>

def SuperTable(+n: Nat, -fam: Family.Code<Index.At(n)>) -> Data:
  SuperEntries(n,fam,n,EffCore.indices_vec(n))

def add_if(flag: Bool, rest: Nat) -> Nat:
  match flag:
    case False{}: rest
    case True{}: 1n+rest

def count_entries(+n: Nat, -fam: Family.Code<Index.At(n)>, +d: Index.At(n),
    +k: Nat, +cs: Finite.Vec(Index.At(n),k), +entries: SuperEntries(n,fam,k,cs)) -> Nat:
  match k:
    case 0n: 0n
    case 1n+p:
      match cs entries:
        case Finite.Cell{c,rest_c} Finite.Cell{SuperEntry{sup,eq},rest_e}:
          add_if(EffCore.opt_idx_eq(n,sup,Some{d}),count_entries(n,fam,d,p,rest_c,rest_e))

def vec_entries_step(+n: Nat, +fam: Family.Code<Index.At(n)>, +d: Index.At(n),
    +c: Index.At(n), +sup: Maybe<&2,Index.At(n)>, +eq: Family.SuperAt(Index.At(n),fam,c,sup),
    +flag: Bool, +hflag: {EffCore.opt_idx_eq(n,sup,Some{d}) == flag : Bool},
    +tail_len: Nat, +tail: Finite.Vec(Subtype<n,fam,d>,tail_len)) ->
    Finite.Vec(Subtype<n,fam,d>,add_if(flag,tail_len)):
  match flag:
    case False{}: tail
    case True{}:
      Finite.Cell{Subtype{c,super_at_cast(n,fam,c,sup,Some{d},EffCore.opt_idx_eq_sound(n,sup,Some{d},hflag),eq)},tail}

def vec_entries(+n: Nat, +fam: Family.Code<Index.At(n)>, +d: Index.At(n),
    +k: Nat, +cs: Finite.Vec(Index.At(n),k), +entries: SuperEntries(n,fam,k,cs)) ->
    Finite.Vec(Subtype<n,fam,d>,count_entries(n,fam,d,k,cs,entries)):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match cs entries:
        case Finite.Cell{c,rest_c} Finite.Cell{SuperEntry{sup,eq},rest_e}:
          vec_entries_step(n,fam,d,c,sup,eq,EffCore.opt_idx_eq(n,sup,Some{d}),{==},
            count_entries(n,fam,d,p,rest_c,rest_e),vec_entries(n,fam,d,p,rest_c,rest_e))

# [impl->req~clafer-compile-realization~1]
def member_count(+n: Nat, +fam: Family.Code<Index.At(n)>, +tab: SuperTable(n,fam), +d: Index.At(n)) -> Nat:
  count_entries(n,fam,d,n,EffCore.indices_vec(n),tab)

# [impl->req~clafer-compile-realization~1]
def member_at(+n: Nat, +fam: Family.Code<Index.At(n)>, +tab: SuperTable(n,fam), +d: Index.At(n),
    +j: Index.At(member_count(n,fam,tab,d))) -> Subtype<n,fam,d>:
  Finite.get(Subtype<n,fam,d>,member_count(n,fam,tab,d),vec_entries(n,fam,d,n,EffCore.indices_vec(n),tab),j)

def member_decl(+n: Nat, +fam: Family.Code<Index.At(n)>, +tab: SuperTable(n,fam), +d: Index.At(n),
    +j: Index.At(member_count(n,fam,tab,d))) -> Index.At(n):
  subtype_decl(n,fam,d,member_at(n,fam,tab,d,j))

def member_edge(+n: Nat, +fam: Family.Code<Index.At(n)>, +tab: SuperTable(n,fam), +d: Index.At(n),
    +j: Index.At(member_count(n,fam,tab,d))) -> Family.SuperAt(Index.At(n),fam,member_decl(n,fam,tab,d,j),Some{d}):
  subtype_edge(n,fam,d,member_at(n,fam,tab,d,j))

# Surjectivity and injectivity of member_at.
def vec_entries_surj_hit(+n: Nat, +fam: Family.Code<Index.At(n)>, +d: Index.At(n),
    +h: Index.At(n), +sup: Maybe<&2,Index.At(n)>, +eq: Family.SuperAt(Index.At(n),fam,h,sup),
    +flag: Bool, +hflag: {EffCore.opt_idx_eq(n,sup,Some{d}) == flag : Bool},
    +tail_len: Nat, +tail: Finite.Vec(Subtype<n,fam,d>,tail_len),
    +c: Index.At(n), +edge: Family.SuperAt(Index.At(n),fam,c,Some{d}), +hc: {h == c : Index.At(n)}) ->
    (&j: Index.At(add_if(flag,tail_len)) ->
      {subtype_decl(n,fam,d,Finite.get(Subtype<n,fam,d>,add_if(flag,tail_len),
         vec_entries_step(n,fam,d,h,sup,eq,flag,hflag,tail_len,tail),j)) == c : Index.At(n)}):
  match flag:
    case True{}: (Index.ZeroIndex{},hc)
    case False{}:
      Index.absurd(
        (&j: Index.At(tail_len) -> {subtype_decl(n,fam,d,Finite.get(Subtype<n,fam,d>,tail_len,tail,j)) == c : Index.At(n)}),
        Logic.false_true(Equal.trans(Bool,False{},EffCore.opt_idx_eq(n,sup,Some{d}),True{},
          Equal.sym(Bool,EffCore.opt_idx_eq(n,sup,Some{d}),False{},hflag),
          EffCore.opt_idx_eq_complete(n,sup,Some{d},super_at_unique(n,fam,h,c,hc,sup,Some{d},eq,edge)))))

def vec_entries_surj_miss(+n: Nat, +fam: Family.Code<Index.At(n)>, +d: Index.At(n),
    +h: Index.At(n), +sup: Maybe<&2,Index.At(n)>, +eq: Family.SuperAt(Index.At(n),fam,h,sup),
    +flag: Bool, +hflag: {EffCore.opt_idx_eq(n,sup,Some{d}) == flag : Bool},
    +tail_len: Nat, +tail: Finite.Vec(Subtype<n,fam,d>,tail_len), +c: Index.At(n),
    rec: &j: Index.At(tail_len) -> {subtype_decl(n,fam,d,Finite.get(Subtype<n,fam,d>,tail_len,tail,j)) == c : Index.At(n)}) ->
    (&j: Index.At(add_if(flag,tail_len)) ->
      {subtype_decl(n,fam,d,Finite.get(Subtype<n,fam,d>,add_if(flag,tail_len),
         vec_entries_step(n,fam,d,h,sup,eq,flag,hflag,tail_len,tail),j)) == c : Index.At(n)}):
  match flag:
    case False{}: rec
    case True{}:
      match rec:
        case (j2,hj2): (Index.NextIndex{j2},hj2)

def vec_entries_surj(+n: Nat, +fam: Family.Code<Index.At(n)>, +d: Index.At(n),
    +k: Nat, +cs: Finite.Vec(Index.At(n),k), +entries: SuperEntries(n,fam,k,cs),
    +c: Index.At(n), +edge: Family.SuperAt(Index.At(n),fam,c,Some{d}),
    +pos: Index.At(k), +hc: {Finite.get(Index.At(n),k,cs,pos) == c : Index.At(n)}) ->
    (&j: Index.At(count_entries(n,fam,d,k,cs,entries)) ->
      {subtype_decl(n,fam,d,Finite.get(Subtype<n,fam,d>,count_entries(n,fam,d,k,cs,entries),
         vec_entries(n,fam,d,k,cs,entries),j)) == c : Index.At(n)}):
  match k:
    case 0n:
      Index.absurd((&j: Index.At(0n) -> {subtype_decl(n,fam,d,Finite.get(Subtype<n,fam,d>,0n,Unit{},j)) == c : Index.At(n)}),pos)
    case 1n+p:
      match cs entries:
        case Finite.Cell{h,rest_c} Finite.Cell{SuperEntry{sup,eq},rest_e}:
          match pos:
            case Index.ZeroIndex{}:
              vec_entries_surj_hit(n,fam,d,h,sup,eq,EffCore.opt_idx_eq(n,sup,Some{d}),{==},
                count_entries(n,fam,d,p,rest_c,rest_e),vec_entries(n,fam,d,p,rest_c,rest_e),c,edge,hc)
            case Index.NextIndex{pos2}:
              vec_entries_surj_miss(n,fam,d,h,sup,eq,EffCore.opt_idx_eq(n,sup,Some{d}),{==},
                count_entries(n,fam,d,p,rest_c,rest_e),vec_entries(n,fam,d,p,rest_c,rest_e),c,
                vec_entries_surj(n,fam,d,p,rest_c,rest_e,c,edge,pos2,hc))

# [proof->req~clafer-compile-realization~1]
def member_surj(+n: Nat, +fam: Family.Code<Index.At(n)>, +tab: SuperTable(n,fam), +d: Index.At(n),
    +c: Index.At(n), +edge: Family.SuperAt(Index.At(n),fam,c,Some{d})) ->
    (&j: Index.At(member_count(n,fam,tab,d)) -> {member_decl(n,fam,tab,d,j) == c : Index.At(n)}):
  vec_entries_surj(n,fam,d,n,EffCore.indices_vec(n),tab,c,edge,c,EffCore.get_indices_vec(n,c))

def VecInj(+n: Nat, +k: Nat, +cs: Finite.Vec(Index.At(n),k)) -> Type:
  @+i1: Index.At(k) -> @+i2: Index.At(k) ->
    {Finite.get(Index.At(n),k,cs,i1) == Finite.get(Index.At(n),k,cs,i2) : Index.At(n)} -> {i1 == i2 : Index.At(k)}

def indices_vec_inj(+n: Nat) -> VecInj(n,n,EffCore.indices_vec(n)):
  i1 => i2 => eq =>
    Equal.trans(Index.At(n),i1,Finite.get(Index.At(n),n,EffCore.indices_vec(n),i1),i2,
      Equal.sym(Index.At(n),Finite.get(Index.At(n),n,EffCore.indices_vec(n),i1),i1,EffCore.get_indices_vec(n,i1)),
      Equal.trans(Index.At(n),Finite.get(Index.At(n),n,EffCore.indices_vec(n),i1),
        Finite.get(Index.At(n),n,EffCore.indices_vec(n),i2),i2,eq,EffCore.get_indices_vec(n,i2)))

def lift_pos(+n: Nat, +p: Nat, +h: Index.At(n), +rest_c: Finite.Vec(Index.At(n),p), +x: Index.At(n),
    found: &pos2: Index.At(p) -> {Finite.get(Index.At(n),p,rest_c,pos2) == x : Index.At(n)}) ->
    (&pos: Index.At(1n+p) -> {Finite.get(Index.At(n),1n+p,Finite.Cell{h,rest_c},pos) == x : Index.At(n)}):
  match found:
    case (pos2,hpos2): (Index.NextIndex{pos2},hpos2)

def vec_entries_in_cs_step(+n: Nat, +fam: Family.Code<Index.At(n)>, +d: Index.At(n),
    +p: Nat, +h: Index.At(n), +rest_c: Finite.Vec(Index.At(n),p),
    +sup: Maybe<&2,Index.At(n)>, +eq: Family.SuperAt(Index.At(n),fam,h,sup),
    +flag: Bool, +hflag: {EffCore.opt_idx_eq(n,sup,Some{d}) == flag : Bool},
    +tail_len: Nat, +tail: Finite.Vec(Subtype<n,fam,d>,tail_len),
    rec: @+j2: Index.At(tail_len) ->
      (&pos2: Index.At(p) -> {Finite.get(Index.At(n),p,rest_c,pos2) == subtype_decl(n,fam,d,Finite.get(Subtype<n,fam,d>,tail_len,tail,j2)) : Index.At(n)}),
    +j: Index.At(add_if(flag,tail_len))) ->
    (&pos: Index.At(1n+p) ->
      {Finite.get(Index.At(n),1n+p,Finite.Cell{h,rest_c},pos) ==
       subtype_decl(n,fam,d,Finite.get(Subtype<n,fam,d>,add_if(flag,tail_len),
         vec_entries_step(n,fam,d,h,sup,eq,flag,hflag,tail_len,tail),j)) : Index.At(n)}):
  match flag:
    case False{}: lift_pos(n,p,h,rest_c,subtype_decl(n,fam,d,Finite.get(Subtype<n,fam,d>,tail_len,tail,j)),rec(j))
    case True{}:
      match j:
        case Index.ZeroIndex{}: (Index.ZeroIndex{},{==})
        case Index.NextIndex{j2}: lift_pos(n,p,h,rest_c,subtype_decl(n,fam,d,Finite.get(Subtype<n,fam,d>,tail_len,tail,j2)),rec(j2))

def vec_entries_in_cs(+n: Nat, +fam: Family.Code<Index.At(n)>, +d: Index.At(n),
    +k: Nat, +cs: Finite.Vec(Index.At(n),k), +entries: SuperEntries(n,fam,k,cs),
    +j: Index.At(count_entries(n,fam,d,k,cs,entries))) ->
    (&pos: Index.At(k) ->
      {Finite.get(Index.At(n),k,cs,pos) ==
       subtype_decl(n,fam,d,Finite.get(Subtype<n,fam,d>,count_entries(n,fam,d,k,cs,entries),
         vec_entries(n,fam,d,k,cs,entries),j)) : Index.At(n)}):
  match k:
    case 0n:
      Index.absurd((&pos: Index.At(0n) -> {Finite.get(Index.At(n),0n,cs,pos) == subtype_decl(n,fam,d,Finite.get(Subtype<n,fam,d>,0n,Unit{},j)) : Index.At(n)}),j)
    case 1n+p:
      match cs entries:
        case Finite.Cell{h,rest_c} Finite.Cell{SuperEntry{sup,eq},rest_e}:
          vec_entries_in_cs_step(n,fam,d,p,h,rest_c,sup,eq,EffCore.opt_idx_eq(n,sup,Some{d}),{==},
            count_entries(n,fam,d,p,rest_c,rest_e),vec_entries(n,fam,d,p,rest_c,rest_e),
            j2 => vec_entries_in_cs(n,fam,d,p,rest_c,rest_e,j2),j)

def vec_entries_inj_hit_miss(+n: Nat, +p: Nat, +h: Index.At(n), +rest_c: Finite.Vec(Index.At(n),p), +x: Index.At(n),
    inj: VecInj(n,1n+p,Finite.Cell{h,rest_c}), +eq_hx: {h == x : Index.At(n)},
    found: &pos2: Index.At(p) -> {Finite.get(Index.At(n),p,rest_c,pos2) == x : Index.At(n)}) -> Empty:
  match found:
    case (+pos2,hpos2):
      Finite.zero_next(p,pos2,
        inj(Index.ZeroIndex{},Index.NextIndex{pos2},
          Equal.trans(Index.At(n),h,x,Finite.get(Index.At(n),p,rest_c,pos2),
            eq_hx,Equal.sym(Index.At(n),Finite.get(Index.At(n),p,rest_c,pos2),x,hpos2))))

def vec_entries_inj_step(+n: Nat, +fam: Family.Code<Index.At(n)>, +d: Index.At(n),
    +p: Nat, +h: Index.At(n), +rest_c: Finite.Vec(Index.At(n),p),
    +sup: Maybe<&2,Index.At(n)>, +eq: Family.SuperAt(Index.At(n),fam,h,sup),
    +flag: Bool, +hflag: {EffCore.opt_idx_eq(n,sup,Some{d}) == flag : Bool},
    +tail_len: Nat, +tail: Finite.Vec(Subtype<n,fam,d>,tail_len),
    inj: VecInj(n,1n+p,Finite.Cell{h,rest_c}),
    in_tail: @+j2: Index.At(tail_len) ->
      (&pos2: Index.At(p) -> {Finite.get(Index.At(n),p,rest_c,pos2) == subtype_decl(n,fam,d,Finite.get(Subtype<n,fam,d>,tail_len,tail,j2)) : Index.At(n)}),
    rec: VecInj(n,p,rest_c) -> @+j1: Index.At(tail_len) -> @+j2: Index.At(tail_len) ->
      {subtype_decl(n,fam,d,Finite.get(Subtype<n,fam,d>,tail_len,tail,j1)) ==
       subtype_decl(n,fam,d,Finite.get(Subtype<n,fam,d>,tail_len,tail,j2)) : Index.At(n)} -> {j1 == j2 : Index.At(tail_len)},
    +j1: Index.At(add_if(flag,tail_len)), +j2: Index.At(add_if(flag,tail_len)),
    eq_decl: {subtype_decl(n,fam,d,Finite.get(Subtype<n,fam,d>,add_if(flag,tail_len),
                vec_entries_step(n,fam,d,h,sup,eq,flag,hflag,tail_len,tail),j1)) ==
              subtype_decl(n,fam,d,Finite.get(Subtype<n,fam,d>,add_if(flag,tail_len),
                vec_entries_step(n,fam,d,h,sup,eq,flag,hflag,tail_len,tail),j2)) : Index.At(n)}) ->
    {j1 == j2 : Index.At(add_if(flag,tail_len))}:
  match flag:
    case False{}:
      rec(i1 => i2 => e => Finite.next_injective(p,i1,i2,inj(Index.NextIndex{i1},Index.NextIndex{i2},e)),j1,j2,eq_decl)
    case True{}:
      match j1 j2:
        case Index.ZeroIndex{} Index.ZeroIndex{}: {==}
        case Index.ZeroIndex{} Index.NextIndex{j2p}:
          Index.absurd({Index.ZeroIndex{} == Index.NextIndex{j2p} : Index.At(1n+tail_len)},
            vec_entries_inj_hit_miss(n,p,h,rest_c,subtype_decl(n,fam,d,Finite.get(Subtype<n,fam,d>,tail_len,tail,j2p)),
              inj,eq_decl,in_tail(j2p)))
        case Index.NextIndex{j1p} Index.ZeroIndex{}:
          Index.absurd({Index.NextIndex{j1p} == Index.ZeroIndex{} : Index.At(1n+tail_len)},
            vec_entries_inj_hit_miss(n,p,h,rest_c,subtype_decl(n,fam,d,Finite.get(Subtype<n,fam,d>,tail_len,tail,j1p)),
              inj,Equal.sym(Index.At(n),subtype_decl(n,fam,d,Finite.get(Subtype<n,fam,d>,tail_len,tail,j1p)),h,eq_decl),
              in_tail(j1p)))
        case Index.NextIndex{j1p} Index.NextIndex{j2p}:
          Equal.cong(Index.At(tail_len),Index.At(1n+tail_len),Index.next(tail_len),j1p,j2p,
            rec(i1 => i2 => e => Finite.next_injective(p,i1,i2,inj(Index.NextIndex{i1},Index.NextIndex{i2},e)),j1p,j2p,eq_decl))

def vec_entries_inj(+n: Nat, +fam: Family.Code<Index.At(n)>, +d: Index.At(n),
    +k: Nat, +cs: Finite.Vec(Index.At(n),k), +entries: SuperEntries(n,fam,k,cs), inj: VecInj(n,k,cs),
    +j1: Index.At(count_entries(n,fam,d,k,cs,entries)), +j2: Index.At(count_entries(n,fam,d,k,cs,entries)),
    eq_decl: {subtype_decl(n,fam,d,Finite.get(Subtype<n,fam,d>,count_entries(n,fam,d,k,cs,entries),vec_entries(n,fam,d,k,cs,entries),j1)) ==
              subtype_decl(n,fam,d,Finite.get(Subtype<n,fam,d>,count_entries(n,fam,d,k,cs,entries),vec_entries(n,fam,d,k,cs,entries),j2)) : Index.At(n)}) ->
    {j1 == j2 : Index.At(count_entries(n,fam,d,k,cs,entries))}:
  match k:
    case 0n: Index.absurd({j1 == j2 : Index.At(0n)},j1)
    case 1n+p:
      match cs entries:
        case Finite.Cell{h,rest_c} Finite.Cell{SuperEntry{sup,eq},rest_e}:
          vec_entries_inj_step(n,fam,d,p,h,rest_c,sup,eq,EffCore.opt_idx_eq(n,sup,Some{d}),{==},
            count_entries(n,fam,d,p,rest_c,rest_e),vec_entries(n,fam,d,p,rest_c,rest_e),inj,
            j2 => vec_entries_in_cs(n,fam,d,p,rest_c,rest_e,j2),
            ti => a => b => e => vec_entries_inj(n,fam,d,p,rest_c,rest_e,ti,a,b,e),j1,j2,eq_decl)

# [proof->req~clafer-compile-realization~1]
def member_inj(+n: Nat, +fam: Family.Code<Index.At(n)>, +tab: SuperTable(n,fam), +d: Index.At(n),
    +j1: Index.At(member_count(n,fam,tab,d)), +j2: Index.At(member_count(n,fam,tab,d)),
    eq_decl: {member_decl(n,fam,tab,d,j1) == member_decl(n,fam,tab,d,j2) : Index.At(n)}) ->
    {j1 == j2 : Index.At(member_count(n,fam,tab,d))}:
  vec_entries_inj(n,fam,d,n,EffCore.indices_vec(n),tab,indices_vec_inj(n),j1,j2,eq_decl)

# ============================================================================
# Section 2: Canonical-Role Fan Binding & Built-in Cover/Disjoint Formulas
# ============================================================================

def fan_vertex(+n: Nat, +fam: Family.Code<Index.At(n)>, +tab: SuperTable(n,fam), +d: Index.At(n),
    v: Arity.Fan<Index.At(member_count(n,fam,tab,d))>) -> Index.At(n):
  match v:
    case Arity.Center{}: d
    case Arity.Member{j}: member_decl(n,fam,tab,d,j)

def subtype_inclusion(+n: Nat, +fam: Family.Code<Index.At(n)>, +d: Index.At(n),
    +st: Subtype<n,fam,d>) -> FamOcc.MapId<Index.At(n),fam>:
  match fam:
    case Family.Code{root,Fn.Code{lookup}}:
      match st:
        case Subtype{c,edge}:
          +c: Index.At(n) = c
          +edge: {Family.super(Index.At(n),lookup(c)) == Some{d} : Maybe<&2,Index.At(n)>} = edge
          FamOcc.Inclusion{c,FamOcc.SelectedBox{
            GroupSupport.head_selected_of_some(Index.At(n),lookup,c,Family.super(Index.At(n),lookup(c)),d,
              Equal.sym(Maybe<&2,Index.At(n)>,Family.super(Index.At(n),lookup(c)),Some{d},edge))}}

def fan_edge(+n: Nat, +fam: Family.Code<Index.At(n)>, +tab: SuperTable(n,fam), +d: Index.At(n),
    j: Index.At(member_count(n,fam,tab,d))) -> FamOcc.MapId<Index.At(n),fam>:
  subtype_inclusion(n,fam,d,member_at(n,fam,tab,d,j))

# [impl->req~clafer-compile-realization~1]
def fan_binding(+n: Nat, +fam: Family.Code<Index.At(n)>, +tab: SuperTable(n,fam), +d: Index.At(n)) ->
    Graph.Code<Arity.Fan<Index.At(member_count(n,fam,tab,d))>,Index.At(member_count(n,fam,tab,d)),
      Index.At(n),FamOcc.MapId<Index.At(n),fam>>:
  Graph.Code{Fn.Code{v => fan_vertex(n,fam,tab,d,v)},Fn.Code{j => fan_edge(n,fam,tab,d,j)}}

def fan_binding_edge_valid(+n: Nat, +fam: Family.Code<Index.At(n)>, +tab: SuperTable(n,fam), +d: Index.At(n),
    +j: Index.At(member_count(n,fam,tab,d)), +st: Subtype<n,fam,d>,
    +hst: {member_at(n,fam,tab,d,j) == st : Subtype<n,fam,d>}) ->
    Graph.EdgeAt(Arity.Fan<Index.At(member_count(n,fam,tab,d))>,Index.At(member_count(n,fam,tab,d)),
      Index.At(n),FamOcc.MapId<Index.At(n),fam>,
      Arity.fan_in(member_count(n,fam,tab,d)),
      Roles.graph(Index.At(n),Index.At(n),fam,Canonical.code(Index.At(n),fam)),
      fan_binding(n,fam,tab,d),j):
  match fam:
    case Family.Code{root,Fn.Code{lookup}}:
      match st:
        case Subtype{c,edge}:
          +fam0: Family.Code<Index.At(n)> = Family.Code{root,Fn.Code{lookup}}
          +c: Index.At(n) = c
          +edge: {Family.super(Index.At(n),lookup(c)) == Some{d} : Maybe<&2,Index.At(n)>} = edge
          +hs: {Some{d} == Family.super(Index.At(n),lookup(c)) : Maybe<&2,Index.At(n)>} =
            Equal.sym(Maybe<&2,Index.At(n)>,Family.super(Index.At(n),lookup(c)),Some{d},edge)
          +arr: FamOcc.MapId<Index.At(n),fam0> = subtype_inclusion(n,fam0,d,Subtype{c,edge})
          (arr,
           (Equal.cong(Subtype<n,fam0,d>,FamOcc.MapId<Index.At(n),fam0>,x => subtype_inclusion(n,fam0,d,x),
              Subtype{c,edge},member_at(n,fam0,tab,d,j),Equal.sym(Subtype<n,fam0,d>,member_at(n,fam0,tab,d,j),Subtype{c,edge},hst)),
            (Equal.trans(Index.At(n),
               Roles.source_inclusion(Index.At(n),Index.At(n),root,lookup,
                 x => sl => Canonical.vertex(Index.At(n),root,lookup,x,sl),
                 c,Family.super(Index.At(n),lookup(c)),
                 GroupSupport.head_selected_of_some(Index.At(n),lookup,c,Family.super(Index.At(n),lookup(c)),d,hs)),
               c,member_decl(n,fam0,tab,d,j),
               GroupSupport.head_selected_source(Index.At(n),root,lookup,c,Family.super(Index.At(n),lookup(c)),d,hs),
               Equal.cong(Subtype<n,fam0,d>,Index.At(n),x => subtype_decl(n,fam0,d,x),
                 Subtype{c,edge},member_at(n,fam0,tab,d,j),Equal.sym(Subtype<n,fam0,d>,member_at(n,fam0,tab,d,j),Subtype{c,edge},hst))),
             GroupSupport.head_selected_target(Index.At(n),root,lookup,c,Family.super(Index.At(n),lookup(c)),d,hs))))

# [proof->req~clafer-compile-realization~1]
def fan_binding_valid(+n: Nat, +fam: Family.Code<Index.At(n)>, +tab: SuperTable(n,fam), +d: Index.At(n)) ->
    Graph.Valid(Arity.Fan<Index.At(member_count(n,fam,tab,d))>,Index.At(member_count(n,fam,tab,d)),
      Index.At(n),FamOcc.MapId<Index.At(n),fam>,
      Arity.fan_in(member_count(n,fam,tab,d)),
      Roles.graph(Index.At(n),Index.At(n),fam,Canonical.code(Index.At(n),fam)),
      fan_binding(n,fam,tab,d)):
  (v => (fan_vertex(n,fam,tab,d,v),{==}),
   j => fan_binding_edge_valid(n,fam,tab,d,j,member_at(n,fam,tab,d,j),{==}))

# [impl->req~clafer-compile-realization~1]
def cover_formula(+n: Nat, +fam: Family.Code<Index.At(n)>, +tab: SuperTable(n,fam), +d: Index.At(n)) ->
    Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Index.At(n),FamOcc.MapId<Index.At(n),fam>>:
  Formula.Formula{Builtin.Cover{member_count(n,fam,tab,d)},fan_binding(n,fam,tab,d)}

# [impl->req~clafer-compile-realization~1]
def disjoint_formula(+n: Nat, +fam: Family.Code<Index.At(n)>, +tab: SuperTable(n,fam), +d: Index.At(n)) ->
    Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Index.At(n),FamOcc.MapId<Index.At(n),fam>>:
  Formula.Formula{Builtin.Disjoint{member_count(n,fam,tab,d)},fan_binding(n,fam,tab,d)}

# [proof->req~clafer-compile-realization~1]
def cover_formula_valid(+n: Nat, +fam: Family.Code<Index.At(n)>, +tab: SuperTable(n,fam), +d: Index.At(n)) ->
    Formula.Valid(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,
      Index.At(n),FamOcc.MapId<Index.At(n),fam>,
      Roles.graph(Index.At(n),Index.At(n),fam,Canonical.code(Index.At(n),fam)),cover_formula(n,fam,tab,d)):
  fan_binding_valid(n,fam,tab,d)

# [proof->req~clafer-compile-realization~1]
def disjoint_formula_valid(+n: Nat, +fam: Family.Code<Index.At(n)>, +tab: SuperTable(n,fam), +d: Index.At(n)) ->
    Formula.Valid(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,
      Index.At(n),FamOcc.MapId<Index.At(n),fam>,
      Roles.graph(Index.At(n),Index.At(n),fam,Canonical.code(Index.At(n),fam)),disjoint_formula(n,fam,tab,d)):
  fan_binding_valid(n,fam,tab,d)

# ============================================================================
# Section 3: Concrete Cover/Disjoint Reflection & Fan-In Packet Bridge
# ============================================================================

def target_path(-U: Data, -a: Arrow.Code<U>, -b: Arrow.Code<U>, same: {a == b : Arrow.Code<U>}) ->
    {Arrow.target(U,a) == Arrow.target(U,b) : Vertex.Code<U>}:
  Equal.cong(Arrow.Code<U>,Vertex.Code<U>,Arrow.target(U),a,b,same)

def arrow_head_cast(-U: Data, -a: Arrow.Code<U>, -b: Arrow.Code<U>, +same: {a == b : Arrow.Code<U>},
    h: Arrow.Head(U,a)) -> Arrow.Head(U,b):
  %same : Arrow.Head(U,_)
  h

def ArrowTargetEq(-U: Data, arr: Arrow.Code<U>, -h: Arrow.Head(U,arr),
    -y: Vertex.Carrier(U,Arrow.target(U,arr))) -> Data:
  match arr:
    case Arrow.Code{s,t,H,I,Raw.Code{Fn.Code{src},Fn.Code{tgt}},k}: {tgt(Vertex.unbox(H,h)) == y : Vertex.Carrier(U,t)}

def arrow_target_eq_transport(-U: Data, -a: Arrow.Code<U>, -b: Arrow.Code<U>,
    +same: {a == b : Arrow.Code<U>}, +h: Arrow.Head(U,a), +y: Vertex.Carrier(U,Arrow.target(U,a)),
    eq: ArrowTargetEq(U,a,h,y)) ->
    ArrowTargetEq(U,b,arrow_head_cast(U,a,b,same,h),
      KeyCast.cast(U,Arrow.target(U,a),Arrow.target(U,b),target_path(U,a,b,same),y)):
  %p@same : ArrowTargetEq(U,_,arrow_head_cast(U,a,_,p,h),
    KeyCast.cast(U,Arrow.target(U,a),Arrow.target(U,_),target_path(U,a,_,p),y))
  eq

def inj_transport(-U: Data, -v1: Vertex.Code<U>, -v2: Vertex.Code<U>, same: {v1 == v2 : Vertex.Code<U>},
    inj: IncAmbient.Injective(Vertex.Carrier(U,v1),U,Vertex.embedding(U,v1))) ->
    IncAmbient.Injective(Vertex.Carrier(U,v2),U,Vertex.embedding(U,v2)):
  %same : IncAmbient.Injective(Vertex.Carrier(U,_),U,Vertex.embedding(U,_))
  inj

def compose_fan_in_eq(-U: Data, -k: Nat, +p: Packet.FanIn<U,k>,
    -diagram: Graph.Code<Arity.Fan<Index.At(k)>,Index.At(k),Vertex.Code<U>,Arrow.Code<U>>,
    -binding: Graph.Code<Arity.Fan<Index.At(k)>,Index.At(k),Vertex.Code<U>,Arrow.Code<U>>,
    same: {Packet.fan_in_code(U,k,p) == diagram : Graph.Code<Arity.Fan<Index.At(k)>,Index.At(k),Vertex.Code<U>,Arrow.Code<U>>}) ->
    Graph.Same(Arity.Fan<Index.At(k)>,Index.At(k),Vertex.Code<U>,Arrow.Code<U>,diagram,binding) ->
    Graph.Same(Arity.Fan<Index.At(k)>,Index.At(k),Vertex.Code<U>,Arrow.Code<U>,Packet.fan_in_code(U,k,p),binding):
  %same : Graph.Same(Arity.Fan<Index.At(k)>,Index.At(k),Vertex.Code<U>,Arrow.Code<U>,_,binding) ->
    Graph.Same(Arity.Fan<Index.At(k)>,Index.At(k),Vertex.Code<U>,Arrow.Code<U>,Packet.fan_in_code(U,k,p),binding)
  equal => equal

def fan_arrow(-U: Data, -k: Nat, +center: Vertex.Code<U>, m: @i: Index.At(k) -> Vertex.Code<U>,
    -H: @i: Index.At(k) -> Data, -I: @i: Index.At(k) -> Data,
    -fs: @i: Index.At(k) -> H(i) -> Vertex.Carrier(U,m(i)),
    -ft: @i: Index.At(k) -> H(i) -> Vertex.Carrier(U,center),
    -fk: @i: Index.At(k) -> H(i) -> I(i), +i: Index.At(k)) -> Arrow.Code<U>:
  Arrow.Code{m(i),center,H(i),I(i),
    CovFamily.member(Index.At(k),Vertex.Carrier(U,center),Packet.Carriers(U,Index.At(k),m),H,I,CovFamily.Code{fs,ft,fk},i),
    CovFamily.key(Index.At(k),Vertex.Carrier(U,center),Packet.Carriers(U,Index.At(k),m),H,I,CovFamily.Code{fs,ft,fk},i)}

def reflect_cover_step(-U: Data, -k: Nat, +c: Vertex.Code<U>, +d: Vertex.Code<U>,
    -mp: @i: Index.At(k) -> Vertex.Code<U>, -mq: @i: Index.At(k) -> Vertex.Code<U>,
    -Hp: @i: Index.At(k) -> Data, -Ip: @i: Index.At(k) -> Data,
    -Hq: @i: Index.At(k) -> Data, -Iq: @i: Index.At(k) -> Data,
    -ps: @i: Index.At(k) -> Hp(i) -> Vertex.Carrier(U,mp(i)),
    -pt: @i: Index.At(k) -> Hp(i) -> Vertex.Carrier(U,c),
    -pk: @i: Index.At(k) -> Hp(i) -> Ip(i),
    -qs: @i: Index.At(k) -> Hq(i) -> Vertex.Carrier(U,mq(i)),
    -qt: @i: Index.At(k) -> Hq(i) -> Vertex.Carrier(U,d),
    -qk: @i: Index.At(k) -> Hq(i) -> Iq(i),
    +csym: {d == c : Vertex.Code<U>},
    edges: @+i: Index.At(k) -> {fan_arrow(U,k,c,mp,Hp,Ip,ps,pt,pk,i) == fan_arrow(U,k,d,mq,Hq,Iq,qs,qt,qk,i) : Arrow.Code<U>},
    inj_c: IncAmbient.Injective(Vertex.Carrier(U,c),U,Vertex.embedding(U,c)), +b: Vertex.Carrier(U,d),
    hit: Coverage.At(Index.At(k),Vertex.Carrier(U,c),Packet.Carriers(U,Index.At(k),mp),
      Packet.Boxes(Index.At(k),Hp),Packet.Boxes(Index.At(k),Ip),
      Packet.wrap_in(Index.At(k),Vertex.Carrier(U,c),Packet.Carriers(U,Index.At(k),mp),Hp,Ip,CovFamily.Code{ps,pt,pk}),
      KeyCast.cast(U,d,c,csym,b))) ->
    Coverage.At(Index.At(k),Vertex.Carrier(U,d),Packet.Carriers(U,Index.At(k),mq),
      Packet.Boxes(Index.At(k),Hq),Packet.Boxes(Index.At(k),Iq),
      Packet.wrap_in(Index.At(k),Vertex.Carrier(U,d),Packet.Carriers(U,Index.At(k),mq),Hq,Iq,CovFamily.Code{qs,qt,qk}),b):
  match hit:
    case (+i,(+hp,htp)):
      -ap: Arrow.Code<U> = fan_arrow(U,k,c,mp,Hp,Ip,ps,pt,pk,i)
      -aq: Arrow.Code<U> = fan_arrow(U,k,d,mq,Hq,Iq,qs,qt,qk,i)
      +ei: {ap == aq : Arrow.Code<U>} = edges(i)
      +vc: {c == d : Vertex.Code<U>} = Equal.sym(Vertex.Code<U>,d,c,csym)
      +bc: Vertex.Carrier(U,c) = KeyCast.cast(U,d,c,csym,b)
      +hq: Vertex.Box<Hq(i)> = arrow_head_cast(U,ap,aq,ei,hp)
      +bd: Vertex.Carrier(U,d) = KeyCast.cast(U,c,d,target_path(U,ap,aq,ei),bc)
      (i,(hq,Equal.trans(Vertex.Carrier(U,d),qt(i,Vertex.unbox(Hq(i),hq)),bd,b,
        arrow_target_eq_transport(U,ap,aq,ei,hp,bc,htp),
        inj_transport(U,c,d,vc,inj_c)(bd,b,
          Vertex.equal_trans(U,d,c,d,bd,bc,b,
            KeyCast.image(U,c,d,target_path(U,ap,aq,ei),bc),KeyCast.image(U,d,c,csym,b))))))

def fan_center_inj(-U: Data, -k: Nat, +c: Vertex.Code<U>, -mp: Index.At(k) -> Vertex.Code<U>,
    res: Ambient.VertexAt(U,Arity.Fan<Index.At(k)>,Fn.Code{Packet.fan_vertex(U,Index.At(k),c,mp)},Arity.Center{})) ->
    IncAmbient.Injective(Vertex.Carrier(U,c),U,Vertex.embedding(U,c)):
  match res:
    case (v,(same,valid)): KeyAdmission.vertex_injective(U,c,KeyAdmission.vertex_transport(U,v,c,same,valid))

def reflect_cover_go(-U: Data, -k: Nat, +p: Packet.FanIn<U,k>, +q: Packet.FanIn<U,k>,
    admitted: Ambient.Admission(U,Arity.Fan<Index.At(k)>,Index.At(k),Packet.fan_in_code(U,k,p)),
    gsame: Graph.Same(Arity.Fan<Index.At(k)>,Index.At(k),Vertex.Code<U>,Arrow.Code<U>,
      Packet.fan_in_code(U,k,p),Packet.fan_in_code(U,k,q)),
    proof: Dispatch.cover(U,k,p)) -> Dispatch.cover(U,k,q):
  match p q:
    case Packet.FanIn{c,mp,Hp,Ip,CovFamily.Code{ps,pt,pk}} Packet.FanIn{d,mq,Hq,Iq,CovFamily.Code{qs,qt,qk}}:
      match admitted:
        case (av,ae):
          match gsame:
            case (vertices,edges):
              +csym: {d == c : Vertex.Code<U>} = Equal.sym(Vertex.Code<U>,c,d,vertices(Arity.Center{}))
              b => reflect_cover_step(U,k,c,d,mp,mq,Hp,Ip,Hq,Iq,ps,pt,pk,qs,qt,qk,csym,edges,
                fan_center_inj(U,k,c,mp,av(Arity.Center{})),
                b,proof(KeyCast.cast(U,d,c,csym,b)))

def reflect_cover_prim(-U: Data, +k: Nat, +q: Packet.FanIn<U,k>,
    +diagram: Graph.Code<Arity.Fan<Index.At(k)>,Index.At(k),Vertex.Code<U>,Arrow.Code<U>>,
    prim: Concrete.Primitive<U,Builtin.Cover{k},diagram>,
    equal: Graph.Same(Arity.Fan<Index.At(k)>,Index.At(k),Vertex.Code<U>,Arrow.Code<U>,
      diagram,Packet.fan_in_code(U,k,q))) -> Dispatch.cover(U,k,q):
  match prim:
    case Concrete.Primitive{p,same,(map,admitted),proof}:
      reflect_cover_go(U,k,p,q,admitted,compose_fan_in_eq(U,k,p,diagram,Packet.fan_in_code(U,k,q),same)(equal),proof)

# [proof->req~clafer-compile-realization~1]
def reflect_cover(-U: Data, +k: Nat, +q: Packet.FanIn<U,k>,
    ev: Concrete.Meaning(U,Builtin.Cover{k},Packet.fan_in_code(U,k,q))) -> Dispatch.cover(U,k,q):
  Envelope.fold(Builtin.Symbol,Arity.vertices,Arity.edges,Vertex.Code<U>,Arrow.Code<U>,
    Concrete.primitive(U),Dispatch.cover(U,k,q),Builtin.Cover{k},Packet.fan_in_code(U,k,q),
    diagram => prim => same => reflect_cover_prim(U,k,q,diagram,prim,same),ev)

def DisjointAt(-U: Data, -k: Nat, q: Packet.FanIn<U,k>) -> Type:
  match q:
    case Packet.FanIn{d,mq,Hq,Iq,CovFamily.Code{qs,qt,qk}}:
      @+i: Index.At(k) -> @+j: Index.At(k) -> @+hq: Vertex.Box<Hq(i)> -> @+kq: Vertex.Box<Hq(j)> ->
      @+yq: Vertex.Carrier(U,d) ->
      {qt(i,Vertex.unbox(Hq(i),hq)) == yq : Vertex.Carrier(U,d)} ->
      {qt(j,Vertex.unbox(Hq(j),kq)) == yq : Vertex.Carrier(U,d)} -> {i == j : Index.At(k)}

# Fixed-binding disjointness certificate retaining two independent full-map
# equalities for the same admitted primitive, so two distinct fan indices
# (i and j) can be transported without copying an affine Graph.Same callback.
# [impl->req~clafer-compile-realization~1]
type DisjointCert<-U: Data, -k: Nat,
    -binding: Graph.Code<Arity.Fan<Index.At(k)>,Index.At(k),Vertex.Code<U>,Arrow.Code<U>>> is Type:
  DisjointCert{
    +diagram: Graph.Code<Arity.Fan<Index.At(k)>,Index.At(k),Vertex.Code<U>,Arrow.Code<U>>,
    primitive: Concrete.Primitive<U,Builtin.Disjoint{k},diagram>,
    eq1: Graph.Same(Arity.Fan<Index.At(k)>,Index.At(k),Vertex.Code<U>,Arrow.Code<U>,diagram,binding),
    eq2: Graph.Same(Arity.Fan<Index.At(k)>,Index.At(k),Vertex.Code<U>,Arrow.Code<U>,diagram,binding)
  }

def disjoint_cert_to_meaning(-U: Data, +k: Nat,
    +binding: Graph.Code<Arity.Fan<Index.At(k)>,Index.At(k),Vertex.Code<U>,Arrow.Code<U>>,
    cert: DisjointCert<U,k,binding>) -> Concrete.Meaning(U,Builtin.Disjoint{k},binding):
  match cert:
    case DisjointCert{diagram,prim,eq1,eq2}:
      Witness.Evidence{diagram,prim,eq1}

def disjoint_cert_transport(-U: Data, +k: Nat,
    +b1: Graph.Code<Arity.Fan<Index.At(k)>,Index.At(k),Vertex.Code<U>,Arrow.Code<U>>,
    +b2: Graph.Code<Arity.Fan<Index.At(k)>,Index.At(k),Vertex.Code<U>,Arrow.Code<U>>,
    s1: Graph.Same(Arity.Fan<Index.At(k)>,Index.At(k),Vertex.Code<U>,Arrow.Code<U>,b1,b2),
    s2: Graph.Same(Arity.Fan<Index.At(k)>,Index.At(k),Vertex.Code<U>,Arrow.Code<U>,b1,b2),
    cert: DisjointCert<U,k,b1>) -> DisjointCert<U,k,b2>:
  match cert:
    case DisjointCert{diagram,prim,eq1,eq2}:
      DisjointCert{diagram,prim,
        Graph.trans(Arity.Fan<Index.At(k)>,Index.At(k),Vertex.Code<U>,Arrow.Code<U>,diagram,b1,b2,eq1,s1),
        Graph.trans(Arity.Fan<Index.At(k)>,Index.At(k),Vertex.Code<U>,Arrow.Code<U>,diagram,b1,b2,eq2,s2)}

def reflect_disjoint_go(-U: Data, -k: Nat, +p: Packet.FanIn<U,k>, +q: Packet.FanIn<U,k>,
    admitted: Ambient.Admission(U,Arity.Fan<Index.At(k)>,Index.At(k),Packet.fan_in_code(U,k,p)),
    gsame1: Graph.Same(Arity.Fan<Index.At(k)>,Index.At(k),Vertex.Code<U>,Arrow.Code<U>,
      Packet.fan_in_code(U,k,p),Packet.fan_in_code(U,k,q)),
    gsame2: Graph.Same(Arity.Fan<Index.At(k)>,Index.At(k),Vertex.Code<U>,Arrow.Code<U>,
      Packet.fan_in_code(U,k,p),Packet.fan_in_code(U,k,q)),
    proof: Dispatch.disjoint(U,k,p)) -> DisjointAt(U,k,q):
  match p q:
    case Packet.FanIn{c,mp,Hp,Ip,CovFamily.Code{ps,pt,pk}} Packet.FanIn{d,mq,Hq,Iq,CovFamily.Code{qs,qt,qk}}:
      match admitted:
        case (av,ae):
          match gsame1:
            case (vertices1,edges1):
              match gsame2:
                case (vertices2,edges2):
                  i => j => hq => kq => yq => hiq => hjq => (
                    -api: Arrow.Code<U> = fan_arrow(U,k,c,mp,Hp,Ip,ps,pt,pk,i)
                    -aqi: Arrow.Code<U> = fan_arrow(U,k,d,mq,Hq,Iq,qs,qt,qk,i)
                    -apj: Arrow.Code<U> = fan_arrow(U,k,c,mp,Hp,Ip,ps,pt,pk,j)
                    -aqj: Arrow.Code<U> = fan_arrow(U,k,d,mq,Hq,Iq,qs,qt,qk,j)
                    +ei: {aqi == api : Arrow.Code<U>} = Equal.sym(Arrow.Code<U>,api,aqi,edges1(i))
                    +ej: {aqj == apj : Arrow.Code<U>} = Equal.sym(Arrow.Code<U>,apj,aqj,edges2(j))
                    +hp: Vertex.Box<Hp(i)> = arrow_head_cast(U,aqi,api,ei,hq)
                    +kp: Vertex.Box<Hp(j)> = arrow_head_cast(U,aqj,apj,ej,kq)
                    +pi: {d == c : Vertex.Code<U>} = target_path(U,aqi,api,ei)
                    +pj: {d == c : Vertex.Code<U>} = target_path(U,aqj,apj,ej)
                    +xi: Vertex.Carrier(U,c) = KeyCast.cast(U,d,c,pi,yq)
                    +xj: Vertex.Carrier(U,c) = KeyCast.cast(U,d,c,pj,yq)
                    proof(i,j,hp,kp,
                      Equal.trans(Vertex.Carrier(U,c),pt(i,Vertex.unbox(Hp(i),hp)),xi,pt(j,Vertex.unbox(Hp(j),kp)),
                        arrow_target_eq_transport(U,aqi,api,ei,hq,yq,hiq),
                        Equal.trans(Vertex.Carrier(U,c),xi,xj,pt(j,Vertex.unbox(Hp(j),kp)),
                          KeyCast.align(U,d,c,pi,pj,yq,
                            fan_center_inj(U,k,c,mp,av(Arity.Center{}))),
                          Equal.sym(Vertex.Carrier(U,c),pt(j,Vertex.unbox(Hp(j),kp)),xj,
                            arrow_target_eq_transport(U,aqj,apj,ej,kq,yq,hjq)))))
                  )

def reflect_disjoint_prim(-U: Data, +k: Nat, +q: Packet.FanIn<U,k>,
    +diagram: Graph.Code<Arity.Fan<Index.At(k)>,Index.At(k),Vertex.Code<U>,Arrow.Code<U>>,
    prim: Concrete.Primitive<U,Builtin.Disjoint{k},diagram>,
    eq1: Graph.Same(Arity.Fan<Index.At(k)>,Index.At(k),Vertex.Code<U>,Arrow.Code<U>,
      diagram,Packet.fan_in_code(U,k,q)),
    eq2: Graph.Same(Arity.Fan<Index.At(k)>,Index.At(k),Vertex.Code<U>,Arrow.Code<U>,
      diagram,Packet.fan_in_code(U,k,q))) -> DisjointAt(U,k,q):
  match prim:
    case Concrete.Primitive{p,same,(map,admitted),proof}:
      reflect_disjoint_go(U,k,p,q,admitted,
        compose_fan_in_eq(U,k,p,diagram,Packet.fan_in_code(U,k,q),same)(eq1),
        compose_fan_in_eq(U,k,p,diagram,Packet.fan_in_code(U,k,q),same)(eq2),
        proof)

# [proof->req~clafer-compile-realization~1]
def reflect_disjoint(-U: Data, +k: Nat, +q: Packet.FanIn<U,k>,
    cert: DisjointCert<U,k,Packet.fan_in_code(U,k,q)>) -> DisjointAt(U,k,q):
  match cert:
    case DisjointCert{diagram,prim,eq1,eq2}:
      reflect_disjoint_prim(U,k,q,diagram,prim,eq1,eq2)

# Canonical inclusion-fan packet over Structural.Configuration<n,U>.
def fan_members(+n: Nat, -U: Data, +fam: Family.Code<Index.At(n)>, +tab: SuperTable(n,fam),
    +s: Structural.Configuration<n,U>, +d: Index.At(n), j: Index.At(member_count(n,fam,tab,d))) -> Vertex.Code<U>:
  Structural.head_at(n,U,s,member_decl(n,fam,tab,d,j))

def FanHead(+n: Nat, -U: Data, +fam: Family.Code<Index.At(n)>, +tab: SuperTable(n,fam),
    +s: Structural.Configuration<n,U>, +d: Index.At(n), j: Index.At(member_count(n,fam,tab,d))) -> Data:
  +vs: Vertex.Code<U> = fan_members(n,U,fam,tab,s,d,j)
  +vt: Vertex.Code<U> = Structural.head_at(n,U,s,d)
  InclNorm.Link<U,Vertex.Carrier(U,vs),Vertex.Carrier(U,vt),Vertex.embedding(U,vs),Vertex.embedding(U,vt)>

def FanIdent(+n: Nat, -U: Data, +fam: Family.Code<Index.At(n)>, +tab: SuperTable(n,fam),
    +s: Structural.Configuration<n,U>, +d: Index.At(n), j: Index.At(member_count(n,fam,tab,d))) -> Data:
  Pair.LinkPair<Vertex.Carrier(U,fan_members(n,U,fam,tab,s,d,j)),Vertex.Carrier(U,Structural.head_at(n,U,s,d))>

def fan_cov_family(+n: Nat, -U: Data, +fam: Family.Code<Index.At(n)>, +tab: SuperTable(n,fam),
    +s: Structural.Configuration<n,U>, +d: Index.At(n)) ->
    CovFamily.Code<Index.At(member_count(n,fam,tab,d)),Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      Packet.Carriers(U,Index.At(member_count(n,fam,tab,d)),fan_members(n,U,fam,tab,s,d)),
      FanHead(n,U,fam,tab,s,d),FanIdent(n,U,fam,tab,s,d)>:
  +vt: Vertex.Code<U> = Structural.head_at(n,U,s,d)
  CovFamily.Code{
    j => l => InclNorm.source(U,Vertex.Carrier(U,fan_members(n,U,fam,tab,s,d,j)),Vertex.Carrier(U,vt),
      Vertex.embedding(U,fan_members(n,U,fam,tab,s,d,j)),Vertex.embedding(U,vt),l),
    j => l => InclNorm.target(U,Vertex.Carrier(U,fan_members(n,U,fam,tab,s,d,j)),Vertex.Carrier(U,vt),
      Vertex.embedding(U,fan_members(n,U,fam,tab,s,d,j)),Vertex.embedding(U,vt),l),
    j => l => InclNorm.identity(U,Vertex.Carrier(U,fan_members(n,U,fam,tab,s,d,j)),Vertex.Carrier(U,vt),
      Vertex.embedding(U,fan_members(n,U,fam,tab,s,d,j)),Vertex.embedding(U,vt),l)
  }

def fan_packet(+n: Nat, -U: Data, +fam: Family.Code<Index.At(n)>, +tab: SuperTable(n,fam),
    +s: Structural.Configuration<n,U>, +d: Index.At(n)) -> Packet.FanIn<U,member_count(n,fam,tab,d)>:
  Packet.FanIn{Structural.head_at(n,U,s,d),fan_members(n,U,fam,tab,s,d),
    FanHead(n,U,fam,tab,s,d),FanIdent(n,U,fam,tab,s,d),fan_cov_family(n,U,fam,tab,s,d)}

def FanCoverAt(+n: Nat, -U: Data, +fam: Family.Code<Index.At(n)>, +tab: SuperTable(n,fam),
    +s: Structural.Configuration<n,U>, +d: Index.At(n), -b: Vertex.Carrier(U,Structural.head_at(n,U,s,d))) -> Type:
  +k: Nat = member_count(n,fam,tab,d)
  Coverage.At(Index.At(k),Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
    Packet.Carriers(U,Index.At(k),fan_members(n,U,fam,tab,s,d)),
    Packet.Boxes(Index.At(k),FanHead(n,U,fam,tab,s,d)),Packet.Boxes(Index.At(k),FanIdent(n,U,fam,tab,s,d)),
    Packet.wrap_in(Index.At(k),Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      Packet.Carriers(U,Index.At(k),fan_members(n,U,fam,tab,s,d)),
      FanHead(n,U,fam,tab,s,d),FanIdent(n,U,fam,tab,s,d),fan_cov_family(n,U,fam,tab,s,d)),b)

def FanGraphSame(+n: Nat, -U: Data, +fam: Family.Code<Index.At(n)>, +tab: SuperTable(n,fam),
    +s: Structural.Configuration<n,U>, +d: Index.At(n),
    +model: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),fam>,Vertex.Code<U>,Arrow.Code<U>>) -> Type:
  +k: Nat = member_count(n,fam,tab,d)
  Graph.Same(Arity.Fan<Index.At(k)>,Index.At(k),Vertex.Code<U>,Arrow.Code<U>,
    Packet.fan_in_code(U,k,fan_packet(n,U,fam,tab,s,d)),
    Graph.compose(Arity.Fan<Index.At(k)>,Index.At(k),Index.At(n),FamOcc.MapId<Index.At(n),fam>,
      Vertex.Code<U>,Arrow.Code<U>,fan_binding(n,fam,tab,d),model))

def fan_packet_vertex_at(+n: Nat, -U: Data, +fam: Family.Code<Index.At(n)>, +tab: SuperTable(n,fam),
    +s: Structural.Configuration<n,U>, +d: Index.At(n), adm_v: Structural.Admitted(n,U,s),
    +v: Arity.Fan<Index.At(member_count(n,fam,tab,d))>) ->
    Ambient.VertexAt(U,Arity.Fan<Index.At(member_count(n,fam,tab,d))>,
      Fn.Code{Packet.fan_vertex(U,Index.At(member_count(n,fam,tab,d)),
        Structural.head_at(n,U,s,d),fan_members(n,U,fam,tab,s,d))},v):
  match v:
    case Arity.Center{}: (Structural.head_at(n,U,s,d),({==},adm_v(d)))
    case Arity.Member{j}: (fan_members(n,U,fam,tab,s,d,j),({==},adm_v(member_decl(n,fam,tab,d,j))))

def fan_packet_admission(+n: Nat, -U: Data, +fam: Family.Code<Index.At(n)>, +tab: SuperTable(n,fam),
    +s: Structural.Configuration<n,U>, +d: Index.At(n),
    adm_v: Structural.Admitted(n,U,s), adm_e1: Structural.Admitted(n,U,s), adm_e2: Structural.Admitted(n,U,s)) ->
    Ambient.Valid(U,Arity.Fan<Index.At(member_count(n,fam,tab,d))>,Index.At(member_count(n,fam,tab,d)),
      Arity.fan_in(member_count(n,fam,tab,d)),
      Packet.fan_in_code(U,member_count(n,fam,tab,d),fan_packet(n,U,fam,tab,s,d))):
  +k: Nat = member_count(n,fam,tab,d)
  +vt: Vertex.Code<U> = Structural.head_at(n,U,s,d)
  ((v => (Packet.fan_vertex(U,Index.At(k),vt,fan_members(n,U,fam,tab,s,d),v),{==}),
    j => (Arrow.Code{fan_members(n,U,fam,tab,s,d,j),vt,FanHead(n,U,fam,tab,s,d,j),FanIdent(n,U,fam,tab,s,d,j),
            InclNorm.span(U,Vertex.Carrier(U,fan_members(n,U,fam,tab,s,d,j)),Vertex.Carrier(U,vt),
              Vertex.embedding(U,fan_members(n,U,fam,tab,s,d,j)),Vertex.embedding(U,vt)),
            InclNorm.key(U,Vertex.Carrier(U,fan_members(n,U,fam,tab,s,d,j)),Vertex.Carrier(U,vt),
              Vertex.embedding(U,fan_members(n,U,fam,tab,s,d,j)),Vertex.embedding(U,vt))},
          ({==},({==},{==})))),
   (v => fan_packet_vertex_at(n,U,fam,tab,s,d,adm_v,v),
    j => (Arrow.Code{fan_members(n,U,fam,tab,s,d,j),vt,FanHead(n,U,fam,tab,s,d,j),FanIdent(n,U,fam,tab,s,d,j),
            InclNorm.span(U,Vertex.Carrier(U,fan_members(n,U,fam,tab,s,d,j)),Vertex.Carrier(U,vt),
              Vertex.embedding(U,fan_members(n,U,fam,tab,s,d,j)),Vertex.embedding(U,vt)),
            InclNorm.key(U,Vertex.Carrier(U,fan_members(n,U,fam,tab,s,d,j)),Vertex.Carrier(U,vt),
              Vertex.embedding(U,fan_members(n,U,fam,tab,s,d,j)),Vertex.embedding(U,vt))},
          ({==},
           Arrow.admit(U,fan_members(n,U,fam,tab,s,d,j),vt,FanHead(n,U,fam,tab,s,d,j),FanIdent(n,U,fam,tab,s,d,j),
             InclNorm.span(U,Vertex.Carrier(U,fan_members(n,U,fam,tab,s,d,j)),Vertex.Carrier(U,vt),
               Vertex.embedding(U,fan_members(n,U,fam,tab,s,d,j)),Vertex.embedding(U,vt)),
             InclNorm.key(U,Vertex.Carrier(U,fan_members(n,U,fam,tab,s,d,j)),Vertex.Carrier(U,vt),
               Vertex.embedding(U,fan_members(n,U,fam,tab,s,d,j)),Vertex.embedding(U,vt)),
             adm_e1(member_decl(n,fam,tab,d,j)),adm_e2(d),
             Interpret.inclusion_key_valid(U,fan_members(n,U,fam,tab,s,d,j),vt))))))

# Polymorphic semantic conditions over any Family.Code<Index.At(n)>.
def FamAbstractCoverAt(+n: Nat, -U: Data, +fam: Family.Code<Index.At(n)>,
    +s: Structural.Configuration<n,U>, +d: Index.At(n)) -> Type:
  @+x: U -> Structural.InHead(n,U,s,d,x) ->
    (&c: Index.At(n) -> (Family.SuperAt(Index.At(n),fam,c,Some{d}) & Structural.InHead(n,U,s,c,x)))

def FamAbstractDisjointAt(+n: Nat, -U: Data, +fam: Family.Code<Index.At(n)>,
    +s: Structural.Configuration<n,U>, +d: Index.At(n)) -> Type:
  @+c: Index.At(n) -> @+e: Index.At(n) ->
    Family.SuperAt(Index.At(n),fam,c,Some{d}) -> Family.SuperAt(Index.At(n),fam,e,Some{d}) ->
    ({c == e : Index.At(n)} -> Empty) ->
    @+x: U -> Structural.InHead(n,U,s,c,x) -> Structural.InHead(n,U,s,e,x) -> Empty

def FamInherits(+n: Nat, -U: Data, +fam: Family.Code<Index.At(n)>, +s: Structural.Configuration<n,U>) -> Type:
  @+c: Index.At(n) -> @+p: Index.At(n) -> Family.SuperAt(Index.At(n),fam,c,Some{p}) ->
    @+x: U -> Structural.InHead(n,U,s,c,x) -> Structural.InHead(n,U,s,p,x)

def cast_in_head_decl(+n: Nat, -U: Data, +s: Structural.Configuration<n,U>,
    +c1: Index.At(n), +c2: Index.At(n), -x: U, eq: {c1 == c2 : Index.At(n)},
    mem: Structural.InHead(n,U,s,c1,x)) -> Structural.InHead(n,U,s,c2,x):
  %eq : Structural.InHead(n,U,s,_,x)
  mem

def carrier_eq_ambient(-U: Data, +v: Vertex.Code<U>, -x1: Vertex.Carrier(U,v), -x2: Vertex.Carrier(U,v), -u: U,
    ex: {x1 == x2 : Vertex.Carrier(U,v)},
    o2: IncAmbient.Equal(Vertex.Carrier(U,v),U,U,Vertex.embedding(U,v),Fn.identity(U),x2,u)) ->
    IncAmbient.Equal(Vertex.Carrier(U,v),U,U,Vertex.embedding(U,v),Fn.identity(U),x1,u):
  %Equal.sym(Vertex.Carrier(U,v),x1,x2,ex) : IncAmbient.Equal(Vertex.Carrier(U,v),U,U,Vertex.embedding(U,v),Fn.identity(U),_,u)
  o2

def fam_cover_to_hit(+n: Nat, -U: Data, +fam: Family.Code<Index.At(n)>, +tab: SuperTable(n,fam),
    +s: Structural.Configuration<n,U>, +d: Index.At(n), +x: U,
    +b: Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
    +owned_b: IncAmbient.Equal(Vertex.Carrier(U,Structural.head_at(n,U,s,d)),U,U,
      Vertex.embedding(U,Structural.head_at(n,U,s,d)),Fn.identity(U),b,x),
    hit: FanCoverAt(n,U,fam,tab,s,d,b)) ->
    (&c: Index.At(n) -> (Family.SuperAt(Index.At(n),fam,c,Some{d}) & Structural.InHead(n,U,s,c,x))):
  match hit:
    case (+j,(Vertex.Box{InclNorm.Link{+a,+b2,lit}},hb2)):
      +c: Index.At(n) = member_decl(n,fam,tab,d,j)
      +vc: Vertex.Code<U> = Structural.head_at(n,U,s,c)
      +vd: Vertex.Code<U> = Structural.head_at(n,U,s,d)
      (c,(member_edge(n,fam,tab,d,j),
          Structural.Member{a,
            Vertex.code_trans(Vertex.Carrier(U,vc),Vertex.Carrier(U,vd),U,U,
              Vertex.embedding(U,vc),Vertex.embedding(U,vd),Fn.identity(U),a,b2,x,
              Vertex.code_sym(Vertex.Carrier(U,vd),Vertex.Carrier(U,vc),U,Vertex.embedding(U,vd),Vertex.embedding(U,vc),b2,a,lit),
              carrier_eq_ambient(U,vd,b2,b,x,hb2,owned_b))}))

def fam_cover_to_mem(+n: Nat, -U: Data, +fam: Family.Code<Index.At(n)>, +tab: SuperTable(n,fam),
    +s: Structural.Configuration<n,U>, +d: Index.At(n),
    cov: Dispatch.cover(U,member_count(n,fam,tab,d),fan_packet(n,U,fam,tab,s,d)),
    +x: U, hx: Structural.InHead(n,U,s,d,x)) ->
    (&c: Index.At(n) -> (Family.SuperAt(Index.At(n),fam,c,Some{d}) & Structural.InHead(n,U,s,c,x))):
  match hx:
    case Structural.Member{+b,owned_b}: fam_cover_to_hit(n,U,fam,tab,s,d,x,b,owned_b,cov(b))

def fam_cover_to(+n: Nat, -U: Data, +fam: Family.Code<Index.At(n)>, +tab: SuperTable(n,fam),
    +s: Structural.Configuration<n,U>, +d: Index.At(n),
    +model: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),fam>,Vertex.Code<U>,Arrow.Code<U>>,
    same: FanGraphSame(n,U,fam,tab,s,d,model),
    sat: FormulaSatisfaction.At(Builtin.Symbol,Arity.vertices,Arity.edges,
      Index.At(n),FamOcc.MapId<Index.At(n),fam>,Vertex.Code<U>,Arrow.Code<U>,
      Concrete.Meaning(U),model,cover_formula(n,fam,tab,d))) -> FamAbstractCoverAt(n,U,fam,s,d):
  +k: Nat = member_count(n,fam,tab,d)
  +pkt: Packet.FanIn<U,k> = fan_packet(n,U,fam,tab,s,d)
  cov: Dispatch.cover(U,k,pkt) =
    reflect_cover(U,k,pkt,
      Concrete.respects(U)(Builtin.Cover{k},
        Graph.compose(Arity.Fan<Index.At(k)>,Index.At(k),Index.At(n),FamOcc.MapId<Index.At(n),fam>,
          Vertex.Code<U>,Arrow.Code<U>,fan_binding(n,fam,tab,d),model),
        Packet.fan_in_code(U,k,pkt),
        Graph.sym(Arity.Fan<Index.At(k)>,Index.At(k),Vertex.Code<U>,Arrow.Code<U>,
          Packet.fan_in_code(U,k,pkt),
          Graph.compose(Arity.Fan<Index.At(k)>,Index.At(k),Index.At(n),FamOcc.MapId<Index.At(n),fam>,
            Vertex.Code<U>,Arrow.Code<U>,fan_binding(n,fam,tab,d),model),same),sat))
  x => hx => fam_cover_to_mem(n,U,fam,tab,s,d,cov,x,hx)

def fam_cover_of_link(+n: Nat, -U: Data, +fam: Family.Code<Index.At(n)>, +tab: SuperTable(n,fam),
    +s: Structural.Configuration<n,U>, +d: Index.At(n),
    +b: Vertex.Carrier(U,Structural.head_at(n,U,s,d)), +u: U,
    +owned_b: IncAmbient.Equal(Vertex.Carrier(U,Structural.head_at(n,U,s,d)),U,U,
      Vertex.embedding(U,Structural.head_at(n,U,s,d)),Fn.identity(U),b,u),
    +j: Index.At(member_count(n,fam,tab,d)), mem_j: Structural.InHead(n,U,s,member_decl(n,fam,tab,d,j),u)) ->
    FanCoverAt(n,U,fam,tab,s,d,b):
  match mem_j:
    case Structural.Member{+a,owned_a}:
      +vc: Vertex.Code<U> = fan_members(n,U,fam,tab,s,d,j)
      +vd: Vertex.Code<U> = Structural.head_at(n,U,s,d)
      (j,(Vertex.Box{InclNorm.Link{a,b,
            Vertex.code_trans(Vertex.Carrier(U,vd),U,Vertex.Carrier(U,vc),U,
              Vertex.embedding(U,vd),Fn.identity(U),Vertex.embedding(U,vc),b,u,a,owned_b,
              Vertex.code_sym(Vertex.Carrier(U,vc),U,U,Vertex.embedding(U,vc),Fn.identity(U),a,u,owned_a))}},{==}))

def fam_cover_of_idx(+n: Nat, -U: Data, +fam: Family.Code<Index.At(n)>, +tab: SuperTable(n,fam),
    +s: Structural.Configuration<n,U>, +d: Index.At(n),
    +b: Vertex.Carrier(U,Structural.head_at(n,U,s,d)), +u: U,
    +owned_b: IncAmbient.Equal(Vertex.Carrier(U,Structural.head_at(n,U,s,d)),U,U,
      Vertex.embedding(U,Structural.head_at(n,U,s,d)),Fn.identity(U),b,u),
    +c: Index.At(n), mem_c: Structural.InHead(n,U,s,c,u),
    surj: &j: Index.At(member_count(n,fam,tab,d)) -> {member_decl(n,fam,tab,d,j) == c : Index.At(n)}) ->
    FanCoverAt(n,U,fam,tab,s,d,b):
  match surj:
    case (+j,hj):
      fam_cover_of_link(n,U,fam,tab,s,d,b,u,owned_b,j,
        cast_in_head_decl(n,U,s,c,member_decl(n,fam,tab,d,j),u,Equal.sym(Index.At(n),member_decl(n,fam,tab,d,j),c,hj),mem_c))

def fam_cover_of_wit(+n: Nat, -U: Data, +fam: Family.Code<Index.At(n)>, +tab: SuperTable(n,fam),
    +s: Structural.Configuration<n,U>, +d: Index.At(n),
    +b: Vertex.Carrier(U,Structural.head_at(n,U,s,d)), +u: U,
    +owned_b: IncAmbient.Equal(Vertex.Carrier(U,Structural.head_at(n,U,s,d)),U,U,
      Vertex.embedding(U,Structural.head_at(n,U,s,d)),Fn.identity(U),b,u),
    wit: &c: Index.At(n) -> (Family.SuperAt(Index.At(n),fam,c,Some{d}) & Structural.InHead(n,U,s,c,u))) ->
    FanCoverAt(n,U,fam,tab,s,d,b):
  match wit:
    case (+c,(+hsup,mem_c)):
      fam_cover_of_idx(n,U,fam,tab,s,d,b,u,owned_b,c,mem_c,member_surj(n,fam,tab,d,c,hsup))

def fam_cover_of_b_use(+n: Nat, -U: Data, +fam: Family.Code<Index.At(n)>, +tab: SuperTable(n,fam),
    +s: Structural.Configuration<n,U>, +d: Index.At(n), cov: FamAbstractCoverAt(n,U,fam,s,d),
    +b: Vertex.Carrier(U,Structural.head_at(n,U,s,d)), +u: U,
    +owned_b: IncAmbient.Equal(Vertex.Carrier(U,Structural.head_at(n,U,s,d)),U,U,
      Vertex.embedding(U,Structural.head_at(n,U,s,d)),Fn.identity(U),b,u)) -> FanCoverAt(n,U,fam,tab,s,d,b):
  fam_cover_of_wit(n,U,fam,tab,s,d,b,u,owned_b,cov(u,Structural.Member{b,owned_b}))

def fam_cover_of_b(+n: Nat, -U: Data, +fam: Family.Code<Index.At(n)>, +tab: SuperTable(n,fam),
    +s: Structural.Configuration<n,U>, +d: Index.At(n), cov: FamAbstractCoverAt(n,U,fam,s,d),
    +b: Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
    real_u: &u: U -> IncAmbient.Equal(Vertex.Carrier(U,Structural.head_at(n,U,s,d)),U,U,
      Vertex.embedding(U,Structural.head_at(n,U,s,d)),Fn.identity(U),b,u)) -> FanCoverAt(n,U,fam,tab,s,d,b):
  match real_u:
    case (+u,owned_b): fam_cover_of_b_use(n,U,fam,tab,s,d,cov,b,u,owned_b)

def fam_cover_of(+n: Nat, -U: Data, +fam: Family.Code<Index.At(n)>, +tab: SuperTable(n,fam),
    +s: Structural.Configuration<n,U>, +d: Index.At(n),
    +model: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),fam>,Vertex.Code<U>,Arrow.Code<U>>,
    same: FanGraphSame(n,U,fam,tab,s,d,model),
    adms: Structural.Copies(4n,Structural.Admitted(n,U,s)),
    cov: FamAbstractCoverAt(n,U,fam,s,d)) ->
    FormulaSatisfaction.At(Builtin.Symbol,Arity.vertices,Arity.edges,
      Index.At(n),FamOcc.MapId<Index.At(n),fam>,Vertex.Code<U>,Arrow.Code<U>,
      Concrete.Meaning(U),model,cover_formula(n,fam,tab,d)):
  match adms:
    case (a1,(a2,(a3,(a4,ar)))):
      +k: Nat = member_count(n,fam,tab,d)
      +pkt: Packet.FanIn<U,k> = fan_packet(n,U,fam,tab,s,d)
      +vd: Vertex.Code<U> = Structural.head_at(n,U,s,d)
      Concrete.respects(U)(Builtin.Cover{k},Packet.fan_in_code(U,k,pkt),
        Graph.compose(Arity.Fan<Index.At(k)>,Index.At(k),Index.At(n),FamOcc.MapId<Index.At(n),fam>,
          Vertex.Code<U>,Arrow.Code<U>,fan_binding(n,fam,tab,d),model),
        same,
        Concrete.introduce(U,Builtin.Cover{k},pkt,fan_packet_admission(n,U,fam,tab,s,d,a1,a2,a3),
          b => fam_cover_of_b(n,U,fam,tab,s,d,cov,b,
            Structural.realize_to_ambient(Vertex.Carrier(U,vd),U,Vertex.embedding(U,vd),b,
              Interpret.vertex_live(U,vd,a4(d))(b)))))

def fam_disjoint_to_mems_use(+n: Nat, -U: Data, +fam: Family.Code<Index.At(n)>, +tab: SuperTable(n,fam),
    +s: Structural.Configuration<n,U>, +d: Index.At(n),
    disj: DisjointAt(U,member_count(n,fam,tab,d),fan_packet(n,U,fam,tab,s,d)),
    +c: Index.At(n), +e: Index.At(n), hne: {c == e : Index.At(n)} -> Empty, +x: U,
    +i: Index.At(member_count(n,fam,tab,d)), +j: Index.At(member_count(n,fam,tab,d)),
    +hi: {member_decl(n,fam,tab,d,i) == c : Index.At(n)}, +hj: {member_decl(n,fam,tab,d,j) == e : Index.At(n)},
    +a1: Vertex.Carrier(U,fan_members(n,U,fam,tab,s,d,i)),
    oa1: IncAmbient.Equal(Vertex.Carrier(U,fan_members(n,U,fam,tab,s,d,i)),U,U,
      Vertex.embedding(U,fan_members(n,U,fam,tab,s,d,i)),Fn.identity(U),a1,x),
    +a2: Vertex.Carrier(U,fan_members(n,U,fam,tab,s,d,j)),
    oa2: IncAmbient.Equal(Vertex.Carrier(U,fan_members(n,U,fam,tab,s,d,j)),U,U,
      Vertex.embedding(U,fan_members(n,U,fam,tab,s,d,j)),Fn.identity(U),a2,x),
    +b: Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
    +ob: IncAmbient.Equal(Vertex.Carrier(U,Structural.head_at(n,U,s,d)),U,U,
      Vertex.embedding(U,Structural.head_at(n,U,s,d)),Fn.identity(U),b,x)) -> Empty:
  +vi: Vertex.Code<U> = fan_members(n,U,fam,tab,s,d,i)
  +vj: Vertex.Code<U> = fan_members(n,U,fam,tab,s,d,j)
  +vd: Vertex.Code<U> = Structural.head_at(n,U,s,d)
  +lit1: IncAmbient.Equal(Vertex.Carrier(U,vd),Vertex.Carrier(U,vi),U,Vertex.embedding(U,vd),Vertex.embedding(U,vi),b,a1) =
    Vertex.code_trans(Vertex.Carrier(U,vd),U,Vertex.Carrier(U,vi),U,Vertex.embedding(U,vd),Fn.identity(U),Vertex.embedding(U,vi),b,x,a1,
      ob,Vertex.code_sym(Vertex.Carrier(U,vi),U,U,Vertex.embedding(U,vi),Fn.identity(U),a1,x,oa1))
  +lit2: IncAmbient.Equal(Vertex.Carrier(U,vd),Vertex.Carrier(U,vj),U,Vertex.embedding(U,vd),Vertex.embedding(U,vj),b,a2) =
    Vertex.code_trans(Vertex.Carrier(U,vd),U,Vertex.Carrier(U,vj),U,Vertex.embedding(U,vd),Fn.identity(U),Vertex.embedding(U,vj),b,x,a2,
      ob,Vertex.code_sym(Vertex.Carrier(U,vj),U,U,Vertex.embedding(U,vj),Fn.identity(U),a2,x,oa2))
  hne(Equal.trans(Index.At(n),c,member_decl(n,fam,tab,d,i),e,
    Equal.sym(Index.At(n),member_decl(n,fam,tab,d,i),c,hi),
    Equal.trans(Index.At(n),member_decl(n,fam,tab,d,i),member_decl(n,fam,tab,d,j),e,
      Equal.cong(Index.At(member_count(n,fam,tab,d)),Index.At(n),z => member_decl(n,fam,tab,d,z),i,j,
        disj(i,j,Vertex.Box{InclNorm.Link{a1,b,lit1}},Vertex.Box{InclNorm.Link{a2,b,lit2}},b,{==},{==})),hj)))

def fam_disjoint_to_mems(+n: Nat, -U: Data, +fam: Family.Code<Index.At(n)>, +tab: SuperTable(n,fam),
    +s: Structural.Configuration<n,U>, +d: Index.At(n),
    disj: DisjointAt(U,member_count(n,fam,tab,d),fan_packet(n,U,fam,tab,s,d)),
    +c: Index.At(n), +e: Index.At(n), hne: {c == e : Index.At(n)} -> Empty, +x: U,
    +i: Index.At(member_count(n,fam,tab,d)), +j: Index.At(member_count(n,fam,tab,d)),
    +hi: {member_decl(n,fam,tab,d,i) == c : Index.At(n)}, +hj: {member_decl(n,fam,tab,d,j) == e : Index.At(n)},
    mi: Structural.InHead(n,U,s,member_decl(n,fam,tab,d,i),x),
    mj: Structural.InHead(n,U,s,member_decl(n,fam,tab,d,j),x),
    mdx: Structural.InHead(n,U,s,d,x)) -> Empty:
  match mi mj mdx:
    case Structural.Member{+a1,oa1} Structural.Member{+a2,oa2} Structural.Member{+b,ob}:
      fam_disjoint_to_mems_use(n,U,fam,tab,s,d,disj,c,e,hne,x,i,j,hi,hj,a1,oa1,a2,oa2,b,ob)

def fam_disjoint_to_pair_use(+n: Nat, -U: Data, +fam: Family.Code<Index.At(n)>, +tab: SuperTable(n,fam),
    +s: Structural.Configuration<n,U>, +d: Index.At(n),
    disj: DisjointAt(U,member_count(n,fam,tab,d),fan_packet(n,U,fam,tab,s,d)),
    +c: Index.At(n), +e: Index.At(n), hne: {c == e : Index.At(n)} -> Empty, +x: U,
    mcx: Structural.InHead(n,U,s,c,x), mex: Structural.InHead(n,U,s,e,x), mdx: Structural.InHead(n,U,s,d,x),
    +i: Index.At(member_count(n,fam,tab,d)), +hi: {member_decl(n,fam,tab,d,i) == c : Index.At(n)},
    +j: Index.At(member_count(n,fam,tab,d)), +hj: {member_decl(n,fam,tab,d,j) == e : Index.At(n)}) -> Empty:
  fam_disjoint_to_mems(n,U,fam,tab,s,d,disj,c,e,hne,x,i,j,hi,hj,
    cast_in_head_decl(n,U,s,c,member_decl(n,fam,tab,d,i),x,Equal.sym(Index.At(n),member_decl(n,fam,tab,d,i),c,hi),mcx),
    cast_in_head_decl(n,U,s,e,member_decl(n,fam,tab,d,j),x,Equal.sym(Index.At(n),member_decl(n,fam,tab,d,j),e,hj),mex),mdx)

def fam_disjoint_to_pair(+n: Nat, -U: Data, +fam: Family.Code<Index.At(n)>, +tab: SuperTable(n,fam),
    +s: Structural.Configuration<n,U>, +d: Index.At(n),
    disj: DisjointAt(U,member_count(n,fam,tab,d),fan_packet(n,U,fam,tab,s,d)),
    +c: Index.At(n), +e: Index.At(n), hne: {c == e : Index.At(n)} -> Empty, +x: U,
    mcx: Structural.InHead(n,U,s,c,x), mex: Structural.InHead(n,U,s,e,x), mdx: Structural.InHead(n,U,s,d,x),
    si: &i: Index.At(member_count(n,fam,tab,d)) -> {member_decl(n,fam,tab,d,i) == c : Index.At(n)},
    sj: &j: Index.At(member_count(n,fam,tab,d)) -> {member_decl(n,fam,tab,d,j) == e : Index.At(n)}) -> Empty:
  match si:
    case (+i,hi):
      match sj:
        case (+j,hj):
          fam_disjoint_to_pair_use(n,U,fam,tab,s,d,disj,c,e,hne,x,mcx,mex,mdx,i,hi,j,hj)

def fam_disjoint_to_app(+n: Nat, -U: Data, +fam: Family.Code<Index.At(n)>, +tab: SuperTable(n,fam),
    +s: Structural.Configuration<n,U>, +d: Index.At(n),
    disj: DisjointAt(U,member_count(n,fam,tab,d),fan_packet(n,U,fam,tab,s,d)),
    inh: FamInherits(n,U,fam,s),
    +c: Index.At(n), +e: Index.At(n),
    +hc: Family.SuperAt(Index.At(n),fam,c,Some{d}), +he: Family.SuperAt(Index.At(n),fam,e,Some{d}),
    hne: {c == e : Index.At(n)} -> Empty, +x: U,
    +mcx: Structural.InHead(n,U,s,c,x), mex: Structural.InHead(n,U,s,e,x)) -> Empty:
  fam_disjoint_to_pair(n,U,fam,tab,s,d,disj,c,e,hne,x,mcx,mex,inh(c,d,hc,x,mcx),
    member_surj(n,fam,tab,d,c,hc),member_surj(n,fam,tab,d,e,he))

def fam_disjoint_to(+n: Nat, -U: Data, +fam: Family.Code<Index.At(n)>, +tab: SuperTable(n,fam),
    +s: Structural.Configuration<n,U>, +d: Index.At(n),
    +model: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),fam>,Vertex.Code<U>,Arrow.Code<U>>,
    same1: FanGraphSame(n,U,fam,tab,s,d,model),
    same2: FanGraphSame(n,U,fam,tab,s,d,model),
    inh: FamInherits(n,U,fam,s),
    cert: DisjointCert<U,member_count(n,fam,tab,d),
      Graph.compose(Arity.Fan<Index.At(member_count(n,fam,tab,d))>,Index.At(member_count(n,fam,tab,d)),
        Index.At(n),FamOcc.MapId<Index.At(n),fam>,Vertex.Code<U>,Arrow.Code<U>,
        fan_binding(n,fam,tab,d),model)>) -> FamAbstractDisjointAt(n,U,fam,s,d):
  +k: Nat = member_count(n,fam,tab,d)
  +pkt: Packet.FanIn<U,k> = fan_packet(n,U,fam,tab,s,d)
  +comp: Graph.Code<Arity.Fan<Index.At(k)>,Index.At(k),Vertex.Code<U>,Arrow.Code<U>> =
    Graph.compose(Arity.Fan<Index.At(k)>,Index.At(k),Index.At(n),FamOcc.MapId<Index.At(n),fam>,
      Vertex.Code<U>,Arrow.Code<U>,fan_binding(n,fam,tab,d),model)
  disj: DisjointAt(U,k,pkt) =
    reflect_disjoint(U,k,pkt,
      disjoint_cert_transport(U,k,comp,Packet.fan_in_code(U,k,pkt),
        Graph.sym(Arity.Fan<Index.At(k)>,Index.At(k),Vertex.Code<U>,Arrow.Code<U>,Packet.fan_in_code(U,k,pkt),comp,same1),
        Graph.sym(Arity.Fan<Index.At(k)>,Index.At(k),Vertex.Code<U>,Arrow.Code<U>,Packet.fan_in_code(U,k,pkt),comp,same2),
        cert))
  c => e => hc => he => hne => x => mcx => mex =>
    fam_disjoint_to_app(n,U,fam,tab,s,d,disj,inh,c,e,hc,he,hne,x,mcx,mex)

def fam_disjoint_of_step_use(+n: Nat, -U: Data, +fam: Family.Code<Index.At(n)>, +tab: SuperTable(n,fam),
    +s: Structural.Configuration<n,U>, +d: Index.At(n), disj: FamAbstractDisjointAt(n,U,fam,s,d),
    +i: Index.At(member_count(n,fam,tab,d)), +j: Index.At(member_count(n,fam,tab,d)),
    +hflag: {EffCore.idx_eq(n,member_decl(n,fam,tab,d,i),member_decl(n,fam,tab,d,j)) == False{} : Bool},
    +a1: Vertex.Carrier(U,fan_members(n,U,fam,tab,s,d,i)), +b1: Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
    +lit1: IncAmbient.Equal(Vertex.Carrier(U,Structural.head_at(n,U,s,d)),Vertex.Carrier(U,fan_members(n,U,fam,tab,s,d,i)),U,
      Vertex.embedding(U,Structural.head_at(n,U,s,d)),Vertex.embedding(U,fan_members(n,U,fam,tab,s,d,i)),b1,a1),
    +a2: Vertex.Carrier(U,fan_members(n,U,fam,tab,s,d,j)), +b2: Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
    +lit2: IncAmbient.Equal(Vertex.Carrier(U,Structural.head_at(n,U,s,d)),Vertex.Carrier(U,fan_members(n,U,fam,tab,s,d,j)),U,
      Vertex.embedding(U,Structural.head_at(n,U,s,d)),Vertex.embedding(U,fan_members(n,U,fam,tab,s,d,j)),b2,a2),
    +hb: {b1 == b2 : Vertex.Carrier(U,Structural.head_at(n,U,s,d))},
    +u: U,
    +ob1: IncAmbient.Equal(Vertex.Carrier(U,Structural.head_at(n,U,s,d)),U,U,
      Vertex.embedding(U,Structural.head_at(n,U,s,d)),Fn.identity(U),b1,u)) ->
    {i == j : Index.At(member_count(n,fam,tab,d))}:
  +ci: Index.At(n) = member_decl(n,fam,tab,d,i)
  +cj: Index.At(n) = member_decl(n,fam,tab,d,j)
  +vi: Vertex.Code<U> = fan_members(n,U,fam,tab,s,d,i)
  +vj: Vertex.Code<U> = fan_members(n,U,fam,tab,s,d,j)
  +vd: Vertex.Code<U> = Structural.head_at(n,U,s,d)
  Index.absurd({i == j : Index.At(member_count(n,fam,tab,d))},
    disj(ci,cj,member_edge(n,fam,tab,d,i),member_edge(n,fam,tab,d,j),
      heq => Logic.false_true(Equal.trans(Bool,False{},EffCore.idx_eq(n,ci,cj),True{},
        Equal.sym(Bool,EffCore.idx_eq(n,ci,cj),False{},hflag),EffCore.idx_eq_complete(n,ci,cj,heq))),
      u,
      Structural.Member{a1,Vertex.code_trans(Vertex.Carrier(U,vi),Vertex.Carrier(U,vd),U,U,
        Vertex.embedding(U,vi),Vertex.embedding(U,vd),Fn.identity(U),a1,b1,u,
        Vertex.code_sym(Vertex.Carrier(U,vd),Vertex.Carrier(U,vi),U,Vertex.embedding(U,vd),Vertex.embedding(U,vi),b1,a1,lit1),ob1)},
      Structural.Member{a2,Vertex.code_trans(Vertex.Carrier(U,vj),Vertex.Carrier(U,vd),U,U,
        Vertex.embedding(U,vj),Vertex.embedding(U,vd),Fn.identity(U),a2,b2,u,
        Vertex.code_sym(Vertex.Carrier(U,vd),Vertex.Carrier(U,vj),U,Vertex.embedding(U,vd),Vertex.embedding(U,vj),b2,a2,lit2),
        carrier_eq_ambient(U,vd,b2,b1,u,Equal.sym(Vertex.Carrier(U,vd),b1,b2,hb),ob1))}))

def fam_disjoint_of_step(+n: Nat, -U: Data, +fam: Family.Code<Index.At(n)>, +tab: SuperTable(n,fam),
    +s: Structural.Configuration<n,U>, +d: Index.At(n), disj: FamAbstractDisjointAt(n,U,fam,s,d),
    +i: Index.At(member_count(n,fam,tab,d)), +j: Index.At(member_count(n,fam,tab,d)),
    +flag: Bool, +hflag: {EffCore.idx_eq(n,member_decl(n,fam,tab,d,i),member_decl(n,fam,tab,d,j)) == flag : Bool},
    +a1: Vertex.Carrier(U,fan_members(n,U,fam,tab,s,d,i)), +b1: Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
    +lit1: IncAmbient.Equal(Vertex.Carrier(U,Structural.head_at(n,U,s,d)),Vertex.Carrier(U,fan_members(n,U,fam,tab,s,d,i)),U,
      Vertex.embedding(U,Structural.head_at(n,U,s,d)),Vertex.embedding(U,fan_members(n,U,fam,tab,s,d,i)),b1,a1),
    +a2: Vertex.Carrier(U,fan_members(n,U,fam,tab,s,d,j)), +b2: Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
    +lit2: IncAmbient.Equal(Vertex.Carrier(U,Structural.head_at(n,U,s,d)),Vertex.Carrier(U,fan_members(n,U,fam,tab,s,d,j)),U,
      Vertex.embedding(U,Structural.head_at(n,U,s,d)),Vertex.embedding(U,fan_members(n,U,fam,tab,s,d,j)),b2,a2),
    +hb: {b1 == b2 : Vertex.Carrier(U,Structural.head_at(n,U,s,d))},
    real_u: &u: U -> IncAmbient.Equal(Vertex.Carrier(U,Structural.head_at(n,U,s,d)),U,U,
      Vertex.embedding(U,Structural.head_at(n,U,s,d)),Fn.identity(U),b1,u)) ->
    {i == j : Index.At(member_count(n,fam,tab,d))}:
  match flag:
    case True{}: member_inj(n,fam,tab,d,i,j,EffCore.idx_eq_sound(n,member_decl(n,fam,tab,d,i),member_decl(n,fam,tab,d,j),hflag))
    case False{}:
      match real_u:
        case (+u,ob1):
          fam_disjoint_of_step_use(n,U,fam,tab,s,d,disj,i,j,hflag,a1,b1,lit1,a2,b2,lit2,hb,u,ob1)

def fam_disjoint_of_links(+n: Nat, -U: Data, +fam: Family.Code<Index.At(n)>, +tab: SuperTable(n,fam),
    +s: Structural.Configuration<n,U>, +d: Index.At(n),
    disj: FamAbstractDisjointAt(n,U,fam,s,d), a4: Structural.Admitted(n,U,s),
    +i: Index.At(member_count(n,fam,tab,d)), +j: Index.At(member_count(n,fam,tab,d)),
    +bh: Vertex.Box<FanHead(n,U,fam,tab,s,d,i)>, +bk: Vertex.Box<FanHead(n,U,fam,tab,s,d,j)>,
    +hb: {InclNorm.target(U,Vertex.Carrier(U,fan_members(n,U,fam,tab,s,d,i)),Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
            Vertex.embedding(U,fan_members(n,U,fam,tab,s,d,i)),Vertex.embedding(U,Structural.head_at(n,U,s,d)),
            Vertex.unbox(FanHead(n,U,fam,tab,s,d,i),bh)) ==
          InclNorm.target(U,Vertex.Carrier(U,fan_members(n,U,fam,tab,s,d,j)),Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
            Vertex.embedding(U,fan_members(n,U,fam,tab,s,d,j)),Vertex.embedding(U,Structural.head_at(n,U,s,d)),
            Vertex.unbox(FanHead(n,U,fam,tab,s,d,j),bk)) : Vertex.Carrier(U,Structural.head_at(n,U,s,d))}) ->
    {i == j : Index.At(member_count(n,fam,tab,d))}:
  match bh bk:
    case Vertex.Box{InclNorm.Link{+a1,+b1,lit1}} Vertex.Box{InclNorm.Link{+a2,+b2,lit2}}:
      +vd: Vertex.Code<U> = Structural.head_at(n,U,s,d)
      fam_disjoint_of_step(n,U,fam,tab,s,d,disj,i,j,
        EffCore.idx_eq(n,member_decl(n,fam,tab,d,i),member_decl(n,fam,tab,d,j)),{==},
        a1,b1,lit1,a2,b2,lit2,hb,
        Structural.realize_to_ambient(Vertex.Carrier(U,vd),U,Vertex.embedding(U,vd),b1,Interpret.vertex_live(U,vd,a4(d))(b1)))

def fam_disjoint_cert_of(+n: Nat, -U: Data, +fam: Family.Code<Index.At(n)>, +tab: SuperTable(n,fam),
    +s: Structural.Configuration<n,U>, +d: Index.At(n),
    +model: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),fam>,Vertex.Code<U>,Arrow.Code<U>>,
    same1: FanGraphSame(n,U,fam,tab,s,d,model),
    same2: FanGraphSame(n,U,fam,tab,s,d,model),
    adms: Structural.Copies(4n,Structural.Admitted(n,U,s)),
    disj: FamAbstractDisjointAt(n,U,fam,s,d)) ->
    DisjointCert<U,member_count(n,fam,tab,d),
      Graph.compose(Arity.Fan<Index.At(member_count(n,fam,tab,d))>,Index.At(member_count(n,fam,tab,d)),
        Index.At(n),FamOcc.MapId<Index.At(n),fam>,Vertex.Code<U>,Arrow.Code<U>,
        fan_binding(n,fam,tab,d),model)>:
  match adms:
    case (a1,(a2,(a3,(a4,ar)))):
      +k: Nat = member_count(n,fam,tab,d)
      +pkt: Packet.FanIn<U,k> = fan_packet(n,U,fam,tab,s,d)
      DisjointCert{
        Packet.fan_in_code(U,k,pkt),
        Concrete.Primitive{pkt,{==},fan_packet_admission(n,U,fam,tab,s,d,a1,a2,a3),
          i => j => bh => bk => hb => fam_disjoint_of_links(n,U,fam,tab,s,d,disj,a4,i,j,bh,bk,hb)},
        same1,same2
      }

def fam_disjoint_of(+n: Nat, -U: Data, +fam: Family.Code<Index.At(n)>, +tab: SuperTable(n,fam),
    +s: Structural.Configuration<n,U>, +d: Index.At(n),
    +model: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),fam>,Vertex.Code<U>,Arrow.Code<U>>,
    same: FanGraphSame(n,U,fam,tab,s,d,model),
    adms: Structural.Copies(4n,Structural.Admitted(n,U,s)),
    disj: FamAbstractDisjointAt(n,U,fam,s,d)) ->
    FormulaSatisfaction.At(Builtin.Symbol,Arity.vertices,Arity.edges,
      Index.At(n),FamOcc.MapId<Index.At(n),fam>,Vertex.Code<U>,Arrow.Code<U>,
      Concrete.Meaning(U),model,disjoint_formula(n,fam,tab,d)):
  match adms:
    case (a1,(a2,(a3,(a4,ar)))):
      +k: Nat = member_count(n,fam,tab,d)
      +pkt: Packet.FanIn<U,k> = fan_packet(n,U,fam,tab,s,d)
      Concrete.respects(U)(Builtin.Disjoint{k},Packet.fan_in_code(U,k,pkt),
        Graph.compose(Arity.Fan<Index.At(k)>,Index.At(k),Index.At(n),FamOcc.MapId<Index.At(n),fam>,
          Vertex.Code<U>,Arrow.Code<U>,fan_binding(n,fam,tab,d),model),
        same,
        Concrete.introduce(U,Builtin.Disjoint{k},pkt,fan_packet_admission(n,U,fam,tab,s,d,a1,a2,a3),
          i => j => bh => bk => hb => fam_disjoint_of_links(n,U,fam,tab,s,d,disj,a4,i,j,bh,bk,hb)))

# ============================================================================
# Section 4: EffCore.Core<n> and CompileFamily (AST) Specializations
# ============================================================================

def incl_arrow_of_pair(+n: Nat, -U: Data, +s: Structural.Configuration<n,U>,
    +src_d: Index.At(n), +dst_d: Index.At(n)) -> Arrow.Code<U>:
  Packet.edge(U,Structural.head_at(n,U,s,src_d),Structural.head_at(n,U,s,dst_d),
    Interpret.inclusion_edge(U,Structural.head_at(n,U,s,src_d),Structural.head_at(n,U,s,dst_d)))

def incl_arrow_of_pair_cong(+n: Nat, -U: Data, +s: Structural.Configuration<n,U>,
    +a1: Index.At(n), +a2: Index.At(n), +b1: Index.At(n), +b2: Index.At(n),
    ea: {a1 == a2 : Index.At(n)}, eb: {b1 == b2 : Index.At(n)}) ->
    {incl_arrow_of_pair(n,U,s,a1,b1) == incl_arrow_of_pair(n,U,s,a2,b2) : Arrow.Code<U>}:
  Equal.trans(Arrow.Code<U>,incl_arrow_of_pair(n,U,s,a1,b1),incl_arrow_of_pair(n,U,s,a2,b1),incl_arrow_of_pair(n,U,s,a2,b2),
    Equal.cong(Index.At(n),Arrow.Code<U>,x => incl_arrow_of_pair(n,U,s,x,b1),a1,a2,ea),
    Equal.cong(Index.At(n),Arrow.Code<U>,y => incl_arrow_of_pair(n,U,s,a2,y),b1,b2,eb))

# --- EffCore.Core<n> ---

def core_entries(+n: Nat, +eff: EffCore.Core<n>, +k: Nat, +cs: Finite.Vec(Index.At(n),k)) ->
    SuperEntries(n,EffCore.core_family(n,eff),k,cs):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match cs:
        case Finite.Cell{c,rest}: Finite.Cell{SuperEntry{EffCore.row_super(n,eff,c),{==}},core_entries(n,eff,p,rest)}

def core_table(+n: Nat, +eff: EffCore.Core<n>) -> SuperTable(n,EffCore.core_family(n,eff)):
  core_entries(n,eff,n,EffCore.indices_vec(n))

def core_member_count(+n: Nat, +eff: EffCore.Core<n>, +d: Index.At(n)) -> Nat:
  member_count(n,EffCore.core_family(n,eff),core_table(n,eff),d)

def core_fan_binding(+n: Nat, +eff: EffCore.Core<n>, +d: Index.At(n)) ->
    Graph.Code<Arity.Fan<Index.At(core_member_count(n,eff,d))>,Index.At(core_member_count(n,eff,d)),
      Index.At(n),FamOcc.MapId<Index.At(n),EffCore.core_family(n,eff)>>:
  fan_binding(n,EffCore.core_family(n,eff),core_table(n,eff),d)

def core_fan_binding_valid(+n: Nat, +eff: EffCore.Core<n>, +d: Index.At(n)) ->
    Graph.Valid(Arity.Fan<Index.At(core_member_count(n,eff,d))>,Index.At(core_member_count(n,eff,d)),
      Index.At(n),FamOcc.MapId<Index.At(n),EffCore.core_family(n,eff)>,
      Arity.fan_in(core_member_count(n,eff,d)),
      Roles.graph(Index.At(n),Index.At(n),EffCore.core_family(n,eff),Canonical.code(Index.At(n),EffCore.core_family(n,eff))),
      core_fan_binding(n,eff,d)):
  fan_binding_valid(n,EffCore.core_family(n,eff),core_table(n,eff),d)

# [impl->req~clafer-compile-realization~1]
def core_cover_formula(+n: Nat, +eff: EffCore.Core<n>, +d: Index.At(n)) ->
    Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Index.At(n),FamOcc.MapId<Index.At(n),EffCore.core_family(n,eff)>>:
  cover_formula(n,EffCore.core_family(n,eff),core_table(n,eff),d)

# [impl->req~clafer-compile-realization~1]
def core_disjoint_formula(+n: Nat, +eff: EffCore.Core<n>, +d: Index.At(n)) ->
    Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Index.At(n),FamOcc.MapId<Index.At(n),EffCore.core_family(n,eff)>>:
  disjoint_formula(n,EffCore.core_family(n,eff),core_table(n,eff),d)

def core_cover_formula_valid(+n: Nat, +eff: EffCore.Core<n>, +d: Index.At(n)) ->
    Formula.Valid(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,
      Index.At(n),FamOcc.MapId<Index.At(n),EffCore.core_family(n,eff)>,
      Roles.graph(Index.At(n),Index.At(n),EffCore.core_family(n,eff),Canonical.code(Index.At(n),EffCore.core_family(n,eff))),
      core_cover_formula(n,eff,d)):
  cover_formula_valid(n,EffCore.core_family(n,eff),core_table(n,eff),d)

def core_disjoint_formula_valid(+n: Nat, +eff: EffCore.Core<n>, +d: Index.At(n)) ->
    Formula.Valid(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,
      Index.At(n),FamOcc.MapId<Index.At(n),EffCore.core_family(n,eff)>,
      Roles.graph(Index.At(n),Index.At(n),EffCore.core_family(n,eff),Canonical.code(Index.At(n),EffCore.core_family(n,eff))),
      core_disjoint_formula(n,eff,d)):
  disjoint_formula_valid(n,EffCore.core_family(n,eff),core_table(n,eff),d)

def core_fan_same_v(+n: Nat, -U: Data, +eff: EffCore.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n), +v: Arity.Fan<Index.At(core_member_count(n,eff,d))>) ->
    {Packet.fan_vertex(U,Index.At(core_member_count(n,eff,d)),Structural.head_at(n,U,s,d),
       fan_members(n,U,EffCore.core_family(n,eff),core_table(n,eff),s,d),v) ==
     Structural.head_at(n,U,s,fan_vertex(n,EffCore.core_family(n,eff),core_table(n,eff),d,v)) : Vertex.Code<U>}:
  match v:
    case Arity.Center{}: {==}
    case Arity.Member{j}: {==}

def core_fan_same_st(+n: Nat, -U: Data, +eff: EffCore.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n), +st: Subtype<n,EffCore.core_family(n,eff),d>) ->
    {incl_arrow_of_pair(n,U,s,subtype_decl(n,EffCore.core_family(n,eff),d,st),d) ==
     Interpret.interpret_edge(n,U,eff,s,subtype_inclusion(n,EffCore.core_family(n,eff),d,st)) : Arrow.Code<U>}:
  with_subtype(n,EffCore.core_family(n,eff),d,
    x => {incl_arrow_of_pair(n,U,s,subtype_decl(n,EffCore.core_family(n,eff),d,x),d) ==
          Interpret.interpret_edge(n,U,eff,s,subtype_inclusion(n,EffCore.core_family(n,eff),d,x)) : Arrow.Code<U>},
    st,
    c => edge => (
      +hs: {Some{d} == EffCore.row_super(n,eff,c) : Maybe<&2,Index.At(n)>} =
        Equal.sym(Maybe<&2,Index.At(n)>,EffCore.row_super(n,eff,c),Some{d},edge)
      +slot: FamOcc.Selected(Index.At(n),EffCore.row_fn(n,eff),c,EffCore.row_super(n,eff,c)) =
        GroupSupport.head_selected_of_some(Index.At(n),EffCore.row_fn(n,eff),c,EffCore.row_super(n,eff,c),d,hs)
      incl_arrow_of_pair_cong(n,U,s,
        c,Interpret.incl_src_decl(n,eff,c,EffCore.row_super(n,eff,c),slot),
        d,Interpret.incl_dst_decl(n,eff,c,EffCore.row_super(n,eff,c),slot),
        Equal.sym(Index.At(n),Interpret.incl_src_decl(n,eff,c,EffCore.row_super(n,eff,c),slot),c,
          GroupSupport.head_selected_source(Index.At(n),EffCore.core_root(n,eff),EffCore.row_fn(n,eff),c,EffCore.row_super(n,eff,c),d,hs)),
        Equal.sym(Index.At(n),Interpret.incl_dst_decl(n,eff,c,EffCore.row_super(n,eff,c),slot),d,
          GroupSupport.head_selected_target(Index.At(n),EffCore.core_root(n,eff),EffCore.row_fn(n,eff),c,EffCore.row_super(n,eff,c),d,hs)))
    ))

def core_fan_same(+n: Nat, -U: Data, +eff: EffCore.Core<n>, +s: Structural.Configuration<n,U>, +d: Index.At(n)) ->
    FanGraphSame(n,U,EffCore.core_family(n,eff),core_table(n,eff),s,d,Interpret.interpret_code(n,U,eff,s)):
  (v => core_fan_same_v(n,U,eff,s,d,v),
   j => core_fan_same_st(n,U,eff,s,d,member_at(n,EffCore.core_family(n,eff),core_table(n,eff),d,j)))

# [proof->req~clafer-compile-realization~1]
def cover_to(+n: Nat, -U: Data, +eff: EffCore.Core<n>, +s: Structural.Configuration<n,U>, +d: Index.At(n),
    sat: FormulaSatisfaction.At(Builtin.Symbol,Arity.vertices,Arity.edges,
      Index.At(n),FamOcc.MapId<Index.At(n),EffCore.core_family(n,eff)>,Vertex.Code<U>,Arrow.Code<U>,
      Concrete.Meaning(U),Interpret.interpret_code(n,U,eff,s),core_cover_formula(n,eff,d))) ->
    Structural.AbstractCoverAt(n,U,eff,s,d):
  fam_cover_to(n,U,EffCore.core_family(n,eff),core_table(n,eff),s,d,Interpret.interpret_code(n,U,eff,s),core_fan_same(n,U,eff,s,d),sat)

# [proof->req~clafer-compile-realization~1]
def cover_of(+n: Nat, -U: Data, +eff: EffCore.Core<n>, +s: Structural.Configuration<n,U>, +d: Index.At(n),
    adms: Structural.Copies(4n,Structural.Admitted(n,U,s)), cov: Structural.AbstractCoverAt(n,U,eff,s,d)) ->
    FormulaSatisfaction.At(Builtin.Symbol,Arity.vertices,Arity.edges,
      Index.At(n),FamOcc.MapId<Index.At(n),EffCore.core_family(n,eff)>,Vertex.Code<U>,Arrow.Code<U>,
      Concrete.Meaning(U),Interpret.interpret_code(n,U,eff,s),core_cover_formula(n,eff,d)):
  fam_cover_of(n,U,EffCore.core_family(n,eff),core_table(n,eff),s,d,Interpret.interpret_code(n,U,eff,s),core_fan_same(n,U,eff,s,d),adms,cov)

# [proof->req~clafer-compile-realization~1]
def disjoint_to(+n: Nat, -U: Data, +eff: EffCore.Core<n>, +s: Structural.Configuration<n,U>, +d: Index.At(n),
    inh: Structural.Inherits(n,U,eff,s),
    cert: DisjointCert<U,core_member_count(n,eff,d),
      Graph.compose(Arity.Fan<Index.At(core_member_count(n,eff,d))>,Index.At(core_member_count(n,eff,d)),
        Index.At(n),FamOcc.MapId<Index.At(n),EffCore.core_family(n,eff)>,Vertex.Code<U>,Arrow.Code<U>,
        core_fan_binding(n,eff,d),Interpret.interpret_code(n,U,eff,s))>) ->
    Structural.AbstractDisjointAt(n,U,eff,s,d):
  fam_disjoint_to(n,U,EffCore.core_family(n,eff),core_table(n,eff),s,d,Interpret.interpret_code(n,U,eff,s),
    core_fan_same(n,U,eff,s,d),core_fan_same(n,U,eff,s,d),inh,cert)

# [proof->req~clafer-compile-realization~1]
def disjoint_cert_of(+n: Nat, -U: Data, +eff: EffCore.Core<n>, +s: Structural.Configuration<n,U>, +d: Index.At(n),
    adms: Structural.Copies(4n,Structural.Admitted(n,U,s)), disj: Structural.AbstractDisjointAt(n,U,eff,s,d)) ->
    DisjointCert<U,core_member_count(n,eff,d),
      Graph.compose(Arity.Fan<Index.At(core_member_count(n,eff,d))>,Index.At(core_member_count(n,eff,d)),
        Index.At(n),FamOcc.MapId<Index.At(n),EffCore.core_family(n,eff)>,Vertex.Code<U>,Arrow.Code<U>,
        core_fan_binding(n,eff,d),Interpret.interpret_code(n,U,eff,s))>:
  fam_disjoint_cert_of(n,U,EffCore.core_family(n,eff),core_table(n,eff),s,d,Interpret.interpret_code(n,U,eff,s),
    core_fan_same(n,U,eff,s,d),core_fan_same(n,U,eff,s,d),adms,disj)

# [proof->req~clafer-compile-realization~1]
def disjoint_of(+n: Nat, -U: Data, +eff: EffCore.Core<n>, +s: Structural.Configuration<n,U>, +d: Index.At(n),
    adms: Structural.Copies(4n,Structural.Admitted(n,U,s)), disj: Structural.AbstractDisjointAt(n,U,eff,s,d)) ->
    FormulaSatisfaction.At(Builtin.Symbol,Arity.vertices,Arity.edges,
      Index.At(n),FamOcc.MapId<Index.At(n),EffCore.core_family(n,eff)>,Vertex.Code<U>,Arrow.Code<U>,
      Concrete.Meaning(U),Interpret.interpret_code(n,U,eff,s),core_disjoint_formula(n,eff,d)):
  fam_disjoint_of(n,U,EffCore.core_family(n,eff),core_table(n,eff),s,d,Interpret.interpret_code(n,U,eff,s),core_fan_same(n,U,eff,s,d),adms,disj)

# --- CompileFamily.family_code(ast, rf) (AST) ---

def ast_entries(+ast: Traversal.AST, +rf: Occurrence.At(ast), +k: Nat, +cs: Finite.Vec(Occurrence.At(ast),k)) ->
    SuperEntries(EffCore.entry_count(ast),CompileFamily.family_code(ast,rf),k,cs):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match cs:
        case Finite.Cell{c,rest}:
          Finite.Cell{SuperEntry{Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),{==}},ast_entries(ast,rf,p,rest)}

def ast_table(+ast: Traversal.AST, +rf: Occurrence.At(ast)) ->
    SuperTable(EffCore.entry_count(ast),CompileFamily.family_code(ast,rf)):
  ast_entries(ast,rf,EffCore.entry_count(ast),EffCore.indices_vec(EffCore.entry_count(ast)))

def ast_member_count(+ast: Traversal.AST, +rf: Occurrence.At(ast), +d: Occurrence.At(ast)) -> Nat:
  member_count(EffCore.entry_count(ast),CompileFamily.family_code(ast,rf),ast_table(ast,rf),d)

def ast_fan_binding(+ast: Traversal.AST, +rf: Occurrence.At(ast), +d: Occurrence.At(ast)) ->
    Graph.Code<Arity.Fan<Index.At(ast_member_count(ast,rf,d))>,Index.At(ast_member_count(ast,rf,d)),
      Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,rf)>>:
  fan_binding(EffCore.entry_count(ast),CompileFamily.family_code(ast,rf),ast_table(ast,rf),d)

def ast_fan_binding_valid(+ast: Traversal.AST, +rf: Occurrence.At(ast), +d: Occurrence.At(ast)) ->
    Graph.Valid(Arity.Fan<Index.At(ast_member_count(ast,rf,d))>,Index.At(ast_member_count(ast,rf,d)),
      Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,rf)>,
      Arity.fan_in(ast_member_count(ast,rf,d)),
      Roles.graph(Occurrence.At(ast),Occurrence.At(ast),CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf)),
      ast_fan_binding(ast,rf,d)):
  fan_binding_valid(EffCore.entry_count(ast),CompileFamily.family_code(ast,rf),ast_table(ast,rf),d)

# [impl->req~clafer-compile-realization~1]
def ast_cover_formula(+ast: Traversal.AST, +rf: Occurrence.At(ast), +d: Occurrence.At(ast)) ->
    Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,
      Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,rf)>>:
  cover_formula(EffCore.entry_count(ast),CompileFamily.family_code(ast,rf),ast_table(ast,rf),d)

# [impl->req~clafer-compile-realization~1]
def ast_disjoint_formula(+ast: Traversal.AST, +rf: Occurrence.At(ast), +d: Occurrence.At(ast)) ->
    Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,
      Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,rf)>>:
  disjoint_formula(EffCore.entry_count(ast),CompileFamily.family_code(ast,rf),ast_table(ast,rf),d)

# [proof->req~clafer-compile-realization~1]
def ast_cover_formula_valid(+ast: Traversal.AST, +rf: Occurrence.At(ast), +d: Occurrence.At(ast)) ->
    Formula.Valid(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,
      Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,rf)>,
      Roles.graph(Occurrence.At(ast),Occurrence.At(ast),CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf)),
      ast_cover_formula(ast,rf,d)):
  cover_formula_valid(EffCore.entry_count(ast),CompileFamily.family_code(ast,rf),ast_table(ast,rf),d)

# [proof->req~clafer-compile-realization~1]
def ast_disjoint_formula_valid(+ast: Traversal.AST, +rf: Occurrence.At(ast), +d: Occurrence.At(ast)) ->
    Formula.Valid(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,
      Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,rf)>,
      Roles.graph(Occurrence.At(ast),Occurrence.At(ast),CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf)),
      ast_disjoint_formula(ast,rf,d)):
  disjoint_formula_valid(EffCore.entry_count(ast),CompileFamily.family_code(ast,rf),ast_table(ast,rf),d)

def ast_super_eq(+ast: Traversal.AST, +rf: Occurrence.At(ast), +c: Occurrence.At(ast)) ->
    {EffCore.row_super(EffCore.entry_count(ast),EffCore.erase_code(ast,rf),c) ==
     Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)) : Maybe<&2,Occurrence.At(ast)>}:
  Equal.cong(Family.Row<Occurrence.At(ast)>,Maybe<&2,Occurrence.At(ast)>,Family.super(Occurrence.At(ast)),
    EffCore.row_at(EffCore.entry_count(ast),EffCore.erase_code(ast,rf),c),CompileFamily.row_at(ast,c),EffCore.erase_row_eq(ast,rf,c))

def ast_fan_same_v(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<EffCore.entry_count(ast),U>, +d: Occurrence.At(ast),
    +v: Arity.Fan<Index.At(ast_member_count(ast,rf,d))>) ->
    {Packet.fan_vertex(U,Index.At(ast_member_count(ast,rf,d)),Structural.head_at(EffCore.entry_count(ast),U,s,d),
       fan_members(EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),ast_table(ast,rf),s,d),v) ==
     Structural.head_at(EffCore.entry_count(ast),U,s,
       fan_vertex(EffCore.entry_count(ast),CompileFamily.family_code(ast,rf),ast_table(ast,rf),d,v)) : Vertex.Code<U>}:
  match v:
    case Arity.Center{}: {==}
    case Arity.Member{j}: {==}

def ast_fan_same_pair(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<EffCore.entry_count(ast),U>, +d: Occurrence.At(ast), +c: Occurrence.At(ast),
    +hs: {Some{d} == Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)) : Maybe<&2,Occurrence.At(ast)>},
    pair: ({Interpret.incl_src_decl(EffCore.entry_count(ast),EffCore.erase_code(ast,rf),c,
              EffCore.row_super(EffCore.entry_count(ast),EffCore.erase_code(ast,rf),c),
              Bridge.cast_selected_opt(EffCore.entry_count(ast),EffCore.erase_code(ast,rf),c,
                Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),
                EffCore.row_super(EffCore.entry_count(ast),EffCore.erase_code(ast,rf),c),
                Equal.sym(Maybe<&2,Occurrence.At(ast)>,
                  EffCore.row_super(EffCore.entry_count(ast),EffCore.erase_code(ast,rf),c),
                  Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),ast_super_eq(ast,rf,c)),
                Bridge.selected_opt_ast_to_core(ast,rf,c,Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),
                  GroupSupport.head_selected_of_some(Occurrence.At(ast),Bridge.ast_row_fn(ast),c,
                    Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),d,hs)))) ==
            Roles.source_inclusion(Occurrence.At(ast),Occurrence.At(ast),CompileFamily.root_at(ast,rf),Bridge.ast_row_fn(ast),
              x => z => Canonical.vertex(Occurrence.At(ast),CompileFamily.root_at(ast,rf),Bridge.ast_row_fn(ast),x,z),c,
              Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),
              GroupSupport.head_selected_of_some(Occurrence.At(ast),Bridge.ast_row_fn(ast),c,
                Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),d,hs)) : Occurrence.At(ast)} &
           {Interpret.incl_dst_decl(EffCore.entry_count(ast),EffCore.erase_code(ast,rf),c,
              EffCore.row_super(EffCore.entry_count(ast),EffCore.erase_code(ast,rf),c),
              Bridge.cast_selected_opt(EffCore.entry_count(ast),EffCore.erase_code(ast,rf),c,
                Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),
                EffCore.row_super(EffCore.entry_count(ast),EffCore.erase_code(ast,rf),c),
                Equal.sym(Maybe<&2,Occurrence.At(ast)>,
                  EffCore.row_super(EffCore.entry_count(ast),EffCore.erase_code(ast,rf),c),
                  Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),ast_super_eq(ast,rf,c)),
                Bridge.selected_opt_ast_to_core(ast,rf,c,Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),
                  GroupSupport.head_selected_of_some(Occurrence.At(ast),Bridge.ast_row_fn(ast),c,
                    Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),d,hs)))) ==
            Roles.target_inclusion(Occurrence.At(ast),Occurrence.At(ast),CompileFamily.root_at(ast,rf),Bridge.ast_row_fn(ast),
              x => z => Canonical.vertex(Occurrence.At(ast),CompileFamily.root_at(ast,rf),Bridge.ast_row_fn(ast),x,z),c,
              Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),
              GroupSupport.head_selected_of_some(Occurrence.At(ast),Bridge.ast_row_fn(ast),c,
                Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),d,hs)) : Occurrence.At(ast)})) ->
    {incl_arrow_of_pair(EffCore.entry_count(ast),U,s,c,d) ==
     incl_arrow_of_pair(EffCore.entry_count(ast),U,s,
       Interpret.incl_src_decl(EffCore.entry_count(ast),EffCore.erase_code(ast,rf),c,
         EffCore.row_super(EffCore.entry_count(ast),EffCore.erase_code(ast,rf),c),
         Bridge.cast_selected_opt(EffCore.entry_count(ast),EffCore.erase_code(ast,rf),c,
           Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),
           EffCore.row_super(EffCore.entry_count(ast),EffCore.erase_code(ast,rf),c),
           Equal.sym(Maybe<&2,Occurrence.At(ast)>,
             EffCore.row_super(EffCore.entry_count(ast),EffCore.erase_code(ast,rf),c),
             Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),ast_super_eq(ast,rf,c)),
           Bridge.selected_opt_ast_to_core(ast,rf,c,Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),
             GroupSupport.head_selected_of_some(Occurrence.At(ast),Bridge.ast_row_fn(ast),c,
               Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),d,hs)))),
       Interpret.incl_dst_decl(EffCore.entry_count(ast),EffCore.erase_code(ast,rf),c,
         EffCore.row_super(EffCore.entry_count(ast),EffCore.erase_code(ast,rf),c),
         Bridge.cast_selected_opt(EffCore.entry_count(ast),EffCore.erase_code(ast,rf),c,
           Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),
           EffCore.row_super(EffCore.entry_count(ast),EffCore.erase_code(ast,rf),c),
           Equal.sym(Maybe<&2,Occurrence.At(ast)>,
             EffCore.row_super(EffCore.entry_count(ast),EffCore.erase_code(ast,rf),c),
             Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),ast_super_eq(ast,rf,c)),
           Bridge.selected_opt_ast_to_core(ast,rf,c,Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),
             GroupSupport.head_selected_of_some(Occurrence.At(ast),Bridge.ast_row_fn(ast),c,
               Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),d,hs))))) : Arrow.Code<U>}:
  match pair:
    case (hsrc,hdst):
      +n: Nat = EffCore.entry_count(ast)
      +m: EffCore.Core<n> = EffCore.erase_code(ast,rf)
      +r0: Occurrence.At(ast) = CompileFamily.root_at(ast,rf)
      +opt_ast: Maybe<&2,Occurrence.At(ast)> = Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c))
      +opt_core: Maybe<&2,Occurrence.At(ast)> = EffCore.row_super(n,m,c)
      +slot_ast: FamOcc.Selected(Occurrence.At(ast),Bridge.ast_row_fn(ast),c,opt_ast) =
        GroupSupport.head_selected_of_some(Occurrence.At(ast),Bridge.ast_row_fn(ast),c,opt_ast,d,hs)
      +slot_core: FamOcc.Selected(Occurrence.At(ast),EffCore.row_fn(n,m),c,opt_core) =
        Bridge.cast_selected_opt(n,m,c,opt_ast,opt_core,
          Equal.sym(Maybe<&2,Occurrence.At(ast)>,opt_core,opt_ast,ast_super_eq(ast,rf,c)),
          Bridge.selected_opt_ast_to_core(ast,rf,c,opt_ast,slot_ast))
      incl_arrow_of_pair_cong(n,U,s,
        c,Interpret.incl_src_decl(n,m,c,opt_core,slot_core),
        d,Interpret.incl_dst_decl(n,m,c,opt_core,slot_core),
        Equal.sym(Occurrence.At(ast),Interpret.incl_src_decl(n,m,c,opt_core,slot_core),c,
          Equal.trans(Occurrence.At(ast),Interpret.incl_src_decl(n,m,c,opt_core,slot_core),
            Roles.source_inclusion(Occurrence.At(ast),Occurrence.At(ast),r0,Bridge.ast_row_fn(ast),
              x => z => Canonical.vertex(Occurrence.At(ast),r0,Bridge.ast_row_fn(ast),x,z),c,opt_ast,slot_ast),
            c,hsrc,GroupSupport.head_selected_source(Occurrence.At(ast),r0,Bridge.ast_row_fn(ast),c,opt_ast,d,hs))),
        Equal.sym(Occurrence.At(ast),Interpret.incl_dst_decl(n,m,c,opt_core,slot_core),d,
          Equal.trans(Occurrence.At(ast),Interpret.incl_dst_decl(n,m,c,opt_core,slot_core),
            Roles.target_inclusion(Occurrence.At(ast),Occurrence.At(ast),r0,Bridge.ast_row_fn(ast),
              x => z => Canonical.vertex(Occurrence.At(ast),r0,Bridge.ast_row_fn(ast),x,z),c,opt_ast,slot_ast),
            d,hdst,GroupSupport.head_selected_target(Occurrence.At(ast),r0,Bridge.ast_row_fn(ast),c,opt_ast,d,hs))))

def ast_fan_same_st(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<EffCore.entry_count(ast),U>, +d: Occurrence.At(ast),
    +st: Subtype<EffCore.entry_count(ast),CompileFamily.family_code(ast,rf),d>) ->
    {incl_arrow_of_pair(EffCore.entry_count(ast),U,s,
       subtype_decl(EffCore.entry_count(ast),CompileFamily.family_code(ast,rf),d,st),d) ==
     Interpret.interpret_edge(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s,
       Bridge.ast_to_core_edge(ast,rf,subtype_inclusion(EffCore.entry_count(ast),CompileFamily.family_code(ast,rf),d,st))) : Arrow.Code<U>}:
  +n: Nat = EffCore.entry_count(ast)
  +m: EffCore.Core<n> = EffCore.erase_code(ast,rf)
  +fam: Family.Code<Occurrence.At(ast)> = CompileFamily.family_code(ast,rf)
  with_subtype(n,fam,d,
    x => {incl_arrow_of_pair(n,U,s,subtype_decl(n,fam,d,x),d) ==
          Interpret.interpret_edge(n,U,m,s,Bridge.ast_to_core_edge(ast,rf,subtype_inclusion(n,fam,d,x))) : Arrow.Code<U>},
    st,
    c => edge => (
      +opt_ast: Maybe<&2,Occurrence.At(ast)> = Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c))
      +opt_core: Maybe<&2,Occurrence.At(ast)> = EffCore.row_super(n,m,c)
      +hs: {Some{d} == opt_ast : Maybe<&2,Occurrence.At(ast)>} = Equal.sym(Maybe<&2,Occurrence.At(ast)>,opt_ast,Some{d},edge)
      ast_fan_same_pair(ast,rf,U,s,d,c,hs,
        Bridge.incl_src_dst_opt_eq(ast,rf,c,opt_ast,opt_core,ast_super_eq(ast,rf,c),
          GroupSupport.head_selected_of_some(Occurrence.At(ast),Bridge.ast_row_fn(ast),c,opt_ast,d,hs)))
    ))

def ast_fan_same(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<EffCore.entry_count(ast),U>, +d: Occurrence.At(ast)) ->
    FanGraphSame(EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),ast_table(ast,rf),s,d,Bridge.interpret_ast_code(ast,rf,U,s)):
  (v => ast_fan_same_v(ast,rf,U,s,d,v),
   j => ast_fan_same_st(ast,rf,U,s,d,member_at(EffCore.entry_count(ast),CompileFamily.family_code(ast,rf),ast_table(ast,rf),d,j)))

def ast_cover_to_wit(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<EffCore.entry_count(ast),U>, +d: Occurrence.At(ast), +x: U,
    wit: &c: Occurrence.At(ast) ->
      (Family.SuperAt(Occurrence.At(ast),CompileFamily.family_code(ast,rf),c,Some{d}) &
       Structural.InHead(EffCore.entry_count(ast),U,s,c,x))) ->
    (&c: Occurrence.At(ast) ->
      ({EffCore.row_super(EffCore.entry_count(ast),EffCore.erase_code(ast,rf),c) == Some{d} : Maybe<&2,Occurrence.At(ast)>} &
       Structural.InHead(EffCore.entry_count(ast),U,s,c,x))):
  match wit:
    case (+c,(hsup,mem)):
      (c,(Equal.trans(Maybe<&2,Occurrence.At(ast)>,EffCore.row_super(EffCore.entry_count(ast),EffCore.erase_code(ast,rf),c),
            Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),Some{d},ast_super_eq(ast,rf,c),hsup),mem))

# [proof->req~clafer-compile-realization~1]
def ast_cover_to(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<EffCore.entry_count(ast),U>, +d: Occurrence.At(ast),
    sat: FormulaSatisfaction.At(Builtin.Symbol,Arity.vertices,Arity.edges,
      Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,rf)>,
      Vertex.Code<U>,Arrow.Code<U>,Concrete.Meaning(U),Bridge.interpret_ast_code(ast,rf,U,s),ast_cover_formula(ast,rf,d))) ->
    Structural.AbstractCoverAt(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s,d):
  fcov: FamAbstractCoverAt(EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,d) =
    fam_cover_to(EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),ast_table(ast,rf),s,d,
      Bridge.interpret_ast_code(ast,rf,U,s),ast_fan_same(ast,rf,U,s,d),sat)
  x => hx => ast_cover_to_wit(ast,rf,U,s,d,x,fcov(x,hx))

def ast_cover_of_wit(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<EffCore.entry_count(ast),U>, +d: Occurrence.At(ast), +x: U,
    wit: &c: Occurrence.At(ast) ->
      ({EffCore.row_super(EffCore.entry_count(ast),EffCore.erase_code(ast,rf),c) == Some{d} : Maybe<&2,Occurrence.At(ast)>} &
       Structural.InHead(EffCore.entry_count(ast),U,s,c,x))) ->
    (&c: Occurrence.At(ast) ->
      (Family.SuperAt(Occurrence.At(ast),CompileFamily.family_code(ast,rf),c,Some{d}) &
       Structural.InHead(EffCore.entry_count(ast),U,s,c,x))):
  match wit:
    case (+c,(hsup,mem)):
      (c,(Equal.trans(Maybe<&2,Occurrence.At(ast)>,Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),
            EffCore.row_super(EffCore.entry_count(ast),EffCore.erase_code(ast,rf),c),Some{d},
            Equal.sym(Maybe<&2,Occurrence.At(ast)>,EffCore.row_super(EffCore.entry_count(ast),EffCore.erase_code(ast,rf),c),
              Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),ast_super_eq(ast,rf,c)),hsup),mem))

# [proof->req~clafer-compile-realization~1]
def ast_cover_of(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<EffCore.entry_count(ast),U>, +d: Occurrence.At(ast),
    adms: Structural.Copies(4n,Structural.Admitted(EffCore.entry_count(ast),U,s)),
    cov: Structural.AbstractCoverAt(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s,d)) ->
    FormulaSatisfaction.At(Builtin.Symbol,Arity.vertices,Arity.edges,
      Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,rf)>,
      Vertex.Code<U>,Arrow.Code<U>,Concrete.Meaning(U),Bridge.interpret_ast_code(ast,rf,U,s),ast_cover_formula(ast,rf,d)):
  fam_cover_of(EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),ast_table(ast,rf),s,d,
    Bridge.interpret_ast_code(ast,rf,U,s),ast_fan_same(ast,rf,U,s,d),adms,
    x => hx => ast_cover_of_wit(ast,rf,U,s,d,x,cov(x,hx)))

# [proof->req~clafer-compile-realization~1]
def ast_disjoint_to(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<EffCore.entry_count(ast),U>, +d: Occurrence.At(ast),
    inh: Structural.Inherits(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s),
    cert: DisjointCert<U,ast_member_count(ast,rf,d),
      Graph.compose(Arity.Fan<Index.At(ast_member_count(ast,rf,d))>,Index.At(ast_member_count(ast,rf,d)),
        Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,rf)>,
        Vertex.Code<U>,Arrow.Code<U>,ast_fan_binding(ast,rf,d),Bridge.interpret_ast_code(ast,rf,U,s))>) ->
    Structural.AbstractDisjointAt(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s,d):
  fdisj: FamAbstractDisjointAt(EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,d) =
    fam_disjoint_to(EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),ast_table(ast,rf),s,d,
      Bridge.interpret_ast_code(ast,rf,U,s),ast_fan_same(ast,rf,U,s,d),ast_fan_same(ast,rf,U,s,d),
      c => p => hcp => x => hcx =>
        inh(c,p,Equal.trans(Maybe<&2,Occurrence.At(ast)>,EffCore.row_super(EffCore.entry_count(ast),EffCore.erase_code(ast,rf),c),
          Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),Some{p},ast_super_eq(ast,rf,c),hcp),x,hcx),cert)
  c => e => hc => he => hne => x => mcx => mex =>
    fdisj(c,e,
      Equal.trans(Maybe<&2,Occurrence.At(ast)>,Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),
        EffCore.row_super(EffCore.entry_count(ast),EffCore.erase_code(ast,rf),c),Some{d},
        Equal.sym(Maybe<&2,Occurrence.At(ast)>,EffCore.row_super(EffCore.entry_count(ast),EffCore.erase_code(ast,rf),c),
          Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),ast_super_eq(ast,rf,c)),hc),
      Equal.trans(Maybe<&2,Occurrence.At(ast)>,Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,e)),
        EffCore.row_super(EffCore.entry_count(ast),EffCore.erase_code(ast,rf),e),Some{d},
        Equal.sym(Maybe<&2,Occurrence.At(ast)>,EffCore.row_super(EffCore.entry_count(ast),EffCore.erase_code(ast,rf),e),
          Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,e)),ast_super_eq(ast,rf,e)),he),
      hne,x,mcx,mex)

# [proof->req~clafer-compile-realization~1]
def ast_disjoint_cert_of(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<EffCore.entry_count(ast),U>, +d: Occurrence.At(ast),
    adms: Structural.Copies(4n,Structural.Admitted(EffCore.entry_count(ast),U,s)),
    disj: Structural.AbstractDisjointAt(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s,d)) ->
    DisjointCert<U,ast_member_count(ast,rf,d),
      Graph.compose(Arity.Fan<Index.At(ast_member_count(ast,rf,d))>,Index.At(ast_member_count(ast,rf,d)),
        Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,rf)>,
        Vertex.Code<U>,Arrow.Code<U>,ast_fan_binding(ast,rf,d),Bridge.interpret_ast_code(ast,rf,U,s))>:
  fam_disjoint_cert_of(EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),ast_table(ast,rf),s,d,
    Bridge.interpret_ast_code(ast,rf,U,s),ast_fan_same(ast,rf,U,s,d),ast_fan_same(ast,rf,U,s,d),adms,
    c => e => hc => he => hne => x => mcx => mex =>
      disj(c,e,
        Equal.trans(Maybe<&2,Occurrence.At(ast)>,EffCore.row_super(EffCore.entry_count(ast),EffCore.erase_code(ast,rf),c),
          Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),Some{d},ast_super_eq(ast,rf,c),hc),
        Equal.trans(Maybe<&2,Occurrence.At(ast)>,EffCore.row_super(EffCore.entry_count(ast),EffCore.erase_code(ast,rf),e),
          Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,e)),Some{d},ast_super_eq(ast,rf,e),he),
        hne,x,mcx,mex))

# [proof->req~clafer-compile-realization~1]
def ast_disjoint_of(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<EffCore.entry_count(ast),U>, +d: Occurrence.At(ast),
    adms: Structural.Copies(4n,Structural.Admitted(EffCore.entry_count(ast),U,s)),
    disj: Structural.AbstractDisjointAt(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s,d)) ->
    FormulaSatisfaction.At(Builtin.Symbol,Arity.vertices,Arity.edges,
      Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,rf)>,
      Vertex.Code<U>,Arrow.Code<U>,Concrete.Meaning(U),Bridge.interpret_ast_code(ast,rf,U,s),ast_disjoint_formula(ast,rf,d)):
  fam_disjoint_of(EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),ast_table(ast,rf),s,d,
    Bridge.interpret_ast_code(ast,rf,U,s),ast_fan_same(ast,rf,U,s,d),adms,
    c => e => hc => he => hne => x => mcx => mex =>
      disj(c,e,
        Equal.trans(Maybe<&2,Occurrence.At(ast)>,EffCore.row_super(EffCore.entry_count(ast),EffCore.erase_code(ast,rf),c),
          Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),Some{d},ast_super_eq(ast,rf,c),hc),
        Equal.trans(Maybe<&2,Occurrence.At(ast)>,EffCore.row_super(EffCore.entry_count(ast),EffCore.erase_code(ast,rf),e),
          Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,e)),Some{d},ast_super_eq(ast,rf,e),he),
        hne,x,mcx,mex))
