import Base
import ../Common/Logic.bend as Logic
import ../Common/Nat.bend as NatLib
import ../Common/Int.bend as IntLib
import ../Common/Fin.bend as FinLib
import ../DPGraph/Span.bend as Span

# Unbounded mathematical integer realization, partial singleton extraction,
# finite integer slices, and corrected guarded Q7 VC semantics
# (SoSyM §4.2.3, Figure 8, Figure 21a–b, §6.1.2, Appendix 4 & Appendix 6).

# ---------------------------------------------------------------------------
# 1. Unbounded integer realization and partial singleton extraction
# ---------------------------------------------------------------------------

# Ambient universe combining n finite non-integer objects with all unbounded
# mathematical integers IntLib.Integer (mirroring Lean `Fin n ⊕ Int`).
# [impl->req~formalcd-integer-realization~1]
type AmbientObj<-n: Nat> is Data:
  Obj{+id: FinLib.At(n)}
  IntVal{+val: IntLib.Integer}

# [impl->req~formalcd-integer-realization~1]
def encode(-n: Nat, +z: IntLib.Integer) -> AmbientObj<n>:
  IntVal{z}

# [impl->req~formalcd-integer-realization~1]
def decode(-n: Nat, +x: AmbientObj<n>) -> Maybe<&2, IntLib.Integer>:
  match x:
    case Obj{_}: None{}
    case IntVal{z}: Some{z}

# [impl->req~formalcd-integer-realization~1]
def is_int_domain(-n: Nat, +x: AmbientObj<n>) -> Bool:
  match x:
    case Obj{_}: False{}
    case IntVal{_}: True{}

# [proof->req~formalcd-integer-realization~1]
def decode_encode(-n: Nat, +z: IntLib.Integer) ->
    {decode(n, encode(n, z)) == Some{z} : Maybe<&2, IntLib.Integer>}:
  {==}

def ambient_eq(+n: Nat, +a: AmbientObj<n>, +b: AmbientObj<n>) -> Bool:
  match a b:
    case Obj{i} Obj{j}: FinLib.fin_eq(n, i, j)
    case Obj{_} IntVal{_}: False{}
    case IntVal{_} Obj{_}: False{}
    case IntVal{x} IntVal{y}: IntLib.int_eq(x, y)

def ambient_eq_refl(+n: Nat, +a: AmbientObj<n>) -> {ambient_eq(n, a, a) == True{} : Bool}:
  match a:
    case Obj{i}: FinLib.fin_eq_refl(n, i)
    case IntVal{x}: IntLib.int_eq_refl(x)

def ambient_eq_sound(+n: Nat, +a: AmbientObj<n>, +b: AmbientObj<n>,
    h: {ambient_eq(n, a, b) == True{} : Bool}) -> {a == b : AmbientObj<n>}:
  match a b:
    case Obj{i} Obj{j}:
      Equal.cong(FinLib.At(n), AmbientObj<n>, k => Obj{k}, i, j, FinLib.fin_eq_sound(n, i, j, h))
    case Obj{i} IntVal{y}:
      Logic.false_eq_true_absurd(h, {Obj{i} == IntVal{y} : AmbientObj<n>})
    case IntVal{x} Obj{j}:
      Logic.false_eq_true_absurd(h, {IntVal{x} == Obj{j} : AmbientObj<n>})
    case IntVal{x} IntVal{y}:
      Equal.cong(IntLib.Integer, AmbientObj<n>, z => IntVal{z}, x, y, IntLib.int_eq_sound(x, y, h))

def ambient_eq_complete(+n: Nat, +a: AmbientObj<n>, +b: AmbientObj<n>,
    h: {a == b : AmbientObj<n>}) -> {ambient_eq(n, a, b) == True{} : Bool}:
  %h : {ambient_eq(n, a, _) == True{} : Bool}
  ambient_eq_refl(n, a)

def mem_ambient(+n: Nat, +x: AmbientObj<n>, +xs: List<&2, AmbientObj<n>>) -> Bool:
  match xs:
    case Nil{}: False{}
    case h <> t: Bool.or(ambient_eq(n, x, h), mem_ambient(n, x, t))

def all_eq_int(+n: Nat, +z: IntLib.Integer, +xs: List<&2, AmbientObj<n>>) -> Bool:
  match xs:
    case Nil{}: True{}
    case Obj{_} <> _: False{}
    case IntVal{w} <> rest: Bool.and(IntLib.int_eq(z, w), all_eq_int(n, z, rest))

def extract_check(+ok: Bool, +z: IntLib.Integer) -> Maybe<&2, IntLib.Integer>:
  match ok:
    case True{}: Some{z}
    case False{}: None{}

# Partial singleton extraction: Some{z} iff xs is nonempty, contains no Obj,
# and every entry equals IntVal{z}; None{} on empty, multiple distinct values,
# or off-domain Obj elements.
# [impl->req~formalcd-integer-realization~1]
def extract(+n: Nat, +xs: List<&2, AmbientObj<n>>) -> Maybe<&2, IntLib.Integer>:
  match xs:
    case Nil{}: None{}
    case Obj{_} <> _: None{}
    case IntVal{z} <> rest: extract_check(all_eq_int(n, z, rest), z)

# [proof->req~formalcd-integer-realization~1]
def extract_encoded(+n: Nat, +z: IntLib.Integer) ->
    {extract(n, [encode(n, z)]) == Some{z} : Maybe<&2, IntLib.Integer>}:
  {==}

# [proof->req~formalcd-integer-realization~1]
def extract_empty(+n: Nat) ->
    {extract(n, Nil{}) == None{} : Maybe<&2, IntLib.Integer>}:
  {==}

# [proof->req~formalcd-integer-realization~1]
def extract_wrong_domain(+n: Nat, +x: AmbientObj<n>,
    +hnd: {is_int_domain(n, x) == False{} : Bool}) ->
    {extract(n, [x]) == None{} : Maybe<&2, IntLib.Integer>}:
  match x:
    case Obj{_}: {==}
    case IntVal{z}:
      Logic.bool_absurd(hnd, {extract(n, [IntVal{z}]) == None{} : Maybe<&2, IntLib.Integer>})

def all_eq_int_mem(+n: Nat, +z: IntLib.Integer, +xs: List<&2, AmbientObj<n>>,
    +x: AmbientObj<n>,
    +hall: {all_eq_int(n, z, xs) == True{} : Bool},
    +hmem: {mem_ambient(n, x, xs) == True{} : Bool}) ->
    {x == IntVal{z} : AmbientObj<n>}:
  match xs:
    case Nil{}:
      Logic.false_eq_true_absurd(hmem, {x == IntVal{z} : AmbientObj<n>})
    case Obj{_} <> _:
      Logic.false_eq_true_absurd(hall, {x == IntVal{z} : AmbientObj<n>})
    case IntVal{w} <> rest:
      Span.or_split_use(ambient_eq(n, x, IntVal{w}), mem_ambient(n, x, rest),
        {x == IntVal{z} : AmbientObj<n>}, hmem,
        eh =>
          +ezw: {z == w : IntLib.Integer} =
            IntLib.int_eq_sound(z, w,
              Logic.and_left(IntLib.int_eq(z, w), all_eq_int(n, z, rest), hall))
          Equal.trans(AmbientObj<n>, x, IntVal{w}, IntVal{z},
            ambient_eq_sound(n, x, IntVal{w}, eh),
            Equal.cong(IntLib.Integer, AmbientObj<n>, k => IntVal{k}, w, z,
              Equal.sym(IntLib.Integer, z, w, ezw))),
        et =>
          all_eq_int_mem(n, z, rest, x,
            Logic.and_right(IntLib.int_eq(z, w), all_eq_int(n, z, rest), hall), et))

def extract_multiple_step(+n: Nat, +z: IntLib.Integer, +rest: List<&2, AmbientObj<n>>,
    +x: AmbientObj<n>, +y: AmbientObj<n>,
    +hx: {mem_ambient(n, x, IntVal{z} <> rest) == True{} : Bool},
    +hy: {mem_ambient(n, y, IntVal{z} <> rest) == True{} : Bool},
    +hne: {ambient_eq(n, x, y) == False{} : Bool},
    +b: Bool, hb: {all_eq_int(n, z, rest) == b : Bool}) ->
    {extract_check(all_eq_int(n, z, rest), z) == None{} : Maybe<&2, IntLib.Integer>}:
  match b:
    case False{}:
      %Equal.sym(Bool, all_eq_int(n, z, rest), False{}, hb) :
        {extract_check(_, z) == None{} : Maybe<&2, IntLib.Integer>}
      {==}
    case True{}:
      +hall: {all_eq_int(n, z, IntVal{z} <> rest) == True{} : Bool} =
        Logic.and_join(IntLib.int_eq(z, z), all_eq_int(n, z, rest), IntLib.int_eq_refl(z), hb)
      +ex: {x == IntVal{z} : AmbientObj<n>} = all_eq_int_mem(n, z, IntVal{z} <> rest, x, hall, hx)
      +ey: {y == IntVal{z} : AmbientObj<n>} = all_eq_int_mem(n, z, IntVal{z} <> rest, y, hall, hy)
      +exy: {x == y : AmbientObj<n>} =
        Equal.trans(AmbientObj<n>, x, IntVal{z}, y, ex, Equal.sym(AmbientObj<n>, y, IntVal{z}, ey))
      +htf: {True{} == False{} : Bool} =
        Equal.trans(Bool, True{}, ambient_eq(n, x, y), False{},
          Equal.sym(Bool, ambient_eq(n, x, y), True{}, ambient_eq_complete(n, x, y, exy)),
          hne)
      Logic.bool_absurd(htf,
        {extract_check(all_eq_int(n, z, rest), z) == None{} : Maybe<&2, IntLib.Integer>})

# General multiple-distinct-elements failure theorem (mirroring FormalCD/Integer.lean).
# [proof->req~formalcd-integer-realization~1]
def extract_multiple(+n: Nat, +xs: List<&2, AmbientObj<n>>,
    +x: AmbientObj<n>, +y: AmbientObj<n>,
    +hx: {mem_ambient(n, x, xs) == True{} : Bool},
    +hy: {mem_ambient(n, y, xs) == True{} : Bool},
    +hne: {ambient_eq(n, x, y) == False{} : Bool}) ->
    {extract(n, xs) == None{} : Maybe<&2, IntLib.Integer>}:
  match xs:
    case Nil{}: {==}
    case Obj{_} <> _: {==}
    case IntVal{z} <> rest:
      extract_multiple_step(n, z, rest, x, y, hx, hy, hne, all_eq_int(n, z, rest), {==})

# Corollary: two distinct integers yield None{}.
# [proof->req~formalcd-integer-realization~1]
def extract_pair_distinct(+n: Nat, +z1: IntLib.Integer, +z2: IntLib.Integer,
    +hne: {IntLib.int_eq(z1, z2) == False{} : Bool}) ->
    {extract(n, [encode(n, z1), encode(n, z2)]) == None{} : Maybe<&2, IntLib.Integer>}:
  %Equal.sym(Bool, IntLib.int_eq(z1, z2), False{}, hne) :
    {extract_check(Bool.and(_, True{}), z1) == None{} : Maybe<&2, IntLib.Integer>}
  {==}

def extract_mem_obj_step(+n: Nat, +z: IntLib.Integer, +rest: List<&2, AmbientObj<n>>,
    +x: AmbientObj<n>,
    +hx: {mem_ambient(n, x, IntVal{z} <> rest) == True{} : Bool},
    +hnd: {is_int_domain(n, x) == False{} : Bool},
    +b: Bool, hb: {all_eq_int(n, z, rest) == b : Bool}) ->
    {extract_check(all_eq_int(n, z, rest), z) == None{} : Maybe<&2, IntLib.Integer>}:
  match b:
    case False{}:
      %Equal.sym(Bool, all_eq_int(n, z, rest), False{}, hb) :
        {extract_check(_, z) == None{} : Maybe<&2, IntLib.Integer>}
      {==}
    case True{}:
      +hall: {all_eq_int(n, z, IntVal{z} <> rest) == True{} : Bool} =
        Logic.and_join(IntLib.int_eq(z, z), all_eq_int(n, z, rest), IntLib.int_eq_refl(z), hb)
      +ex: {x == IntVal{z} : AmbientObj<n>} = all_eq_int_mem(n, z, IntVal{z} <> rest, x, hall, hx)
      +htf: {True{} == False{} : Bool} =
        Equal.trans(Bool, True{}, is_int_domain(n, x), False{},
          Equal.sym(Bool, is_int_domain(n, x), True{},
            Equal.cong(AmbientObj<n>, Bool, o => is_int_domain(n, o), x, IntVal{z}, ex)),
          hnd)
      Logic.bool_absurd(htf,
        {extract_check(all_eq_int(n, z, rest), z) == None{} : Maybe<&2, IntLib.Integer>})

# General off-domain failure theorem: any collection containing a non-integer Obj yields None{}.
# [proof->req~formalcd-integer-realization~1]
def extract_mem_wrong_domain(+n: Nat, +xs: List<&2, AmbientObj<n>>,
    +x: AmbientObj<n>,
    +hx: {mem_ambient(n, x, xs) == True{} : Bool},
    +hnd: {is_int_domain(n, x) == False{} : Bool}) ->
    {extract(n, xs) == None{} : Maybe<&2, IntLib.Integer>}:
  match xs:
    case Nil{}: {==}
    case Obj{_} <> _: {==}
    case IntVal{z} <> rest:
      extract_mem_obj_step(n, z, rest, x, hx, hnd, all_eq_int(n, z, rest), {==})

# ---------------------------------------------------------------------------
# 2. Finite integer slice, comparison operators, and guarded Q7 VC semantics
# ---------------------------------------------------------------------------

# [impl->req~formalcd-vc-semantics~1]
type FinIntReal<-nu: Nat> is Data:
  FinIntReal{
    +is_int: FinLib.Vec(Bool, nu),
    +val: FinLib.Vec(IntLib.Integer, nu)
  }

def fin_int_is_int(-nu: Nat, r: FinIntReal<nu>) -> FinLib.Vec(Bool, nu):
  match r:
    case FinIntReal{ii, _}: ii

def fin_int_val(-nu: Nat, r: FinIntReal<nu>) -> FinLib.Vec(IntLib.Integer, nu):
  match r:
    case FinIntReal{_, v}: v

def fin_to_ambient_step(+nu: Nat, +is_i: Bool, +z: IntLib.Integer, +u: FinLib.At(nu)) ->
    AmbientObj<nu>:
  match is_i:
    case True{}: IntVal{z}
    case False{}: Obj{u}

# Embed a finite universe object into AmbientObj<nu> using the FinIntReal slice.
# [impl->req~formalcd-vc-semantics~1]
def fin_to_ambient(+nu: Nat, +int_r: FinIntReal<nu>, +u: FinLib.At(nu)) -> AmbientObj<nu>:
  match int_r:
    case FinIntReal{ii, vs}:
      fin_to_ambient_step(nu, FinLib.get(Bool, nu, ii, u), FinLib.get(IntLib.Integer, nu, vs, u), u)

def fin_decode(+nu: Nat, +int_r: FinIntReal<nu>, +u: FinLib.At(nu)) -> Maybe<&2, IntLib.Integer>:
  decode(nu, fin_to_ambient(nu, int_r, u))

# [impl->req~formalcd-vc-semantics~1]
type CmpOp is Data:
  CmpLe{}
  CmpLt{}
  CmpEq{}
  CmpNe{}

# [impl->req~formalcd-vc-semantics~1]
def eval_cmp(+op: CmpOp, +a: IntLib.Integer, +b: IntLib.Integer) -> Bool:
  match op:
    case CmpLe{}: IntLib.int_le_bool(a, b)
    case CmpLt{}: IntLib.int_lt_bool(a, b)
    case CmpEq{}: IntLib.int_eq(a, b)
    case CmpNe{}: Bool.not(IntLib.int_eq(a, b))

# [proof->req~formalcd-vc-semantics~1]
def cmp_le_refl(+a: IntLib.Integer) -> {eval_cmp(CmpLe{}, a, a) == True{} : Bool}:
  IntLib.int_le_refl(a)

# [proof->req~formalcd-vc-semantics~1]
def cmp_ne_irrefl(+a: IntLib.Integer) -> {eval_cmp(CmpNe{}, a, a) == False{} : Bool}:
  %Equal.sym(Bool, IntLib.int_eq(a, a), True{}, IntLib.int_eq_refl(a)) :
    {Bool.not(_) == False{} : Bool}
  {==}

# [proof->req~formalcd-vc-semantics~1]
def cmp_eq_refl(+a: IntLib.Integer) -> {eval_cmp(CmpEq{}, a, a) == True{} : Bool}:
  IntLib.int_eq_refl(a)

def nat_lt_irrefl(+n: Nat) -> {NatLib.is_le(1n+n, n) == False{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+p: nat_lt_irrefl(p)

# [proof->req~formalcd-vc-semantics~1]
def cmp_lt_irrefl(+a: IntLib.Integer) -> {eval_cmp(CmpLt{}, a, a) == False{} : Bool}:
  match a:
    case IntLib.Nonnegative{m}: nat_lt_irrefl(m)
    case IntLib.Negative{m}: nat_lt_irrefl(m)

def prepend_if(-A: Data, +hit: Bool, +x: A, +rest: List<&2, A>) -> List<&2, A>:
  match hit:
    case True{}: x <> rest
    case False{}: rest

# Collect the version fiber of x in ver_sp as ambient objects, then extract its
# unique realized integer via `extract`.
# [impl->req~formalcd-vc-semantics~1]
def version_fiber_ambient(+nu: Nat, +ver_sp: Span.Span(nu, nu),
    +int_r: FinIntReal<nu>, +x: FinLib.At(nu)) -> List<&2, AmbientObj<nu>>:
  match ver_sp:
    case Nil{}: Nil{}
    case Span.Link{s, t} <> rest:
      prepend_if(AmbientObj<nu>, FinLib.fin_eq(nu, s, x),
        fin_to_ambient(nu, int_r, t),
        version_fiber_ambient(nu, rest, int_r, x))

# [impl->req~formalcd-vc-semantics~1]
def extract_fin_version(+nu: Nat, +ver_sp: Span.Span(nu, nu),
    +int_r: FinIntReal<nu>, +x: FinLib.At(nu)) -> Maybe<&2, IntLib.Integer>:
  extract(nu, version_fiber_ambient(nu, ver_sp, int_r, x))

def cmp_extracted(+op: CmpOp,
    +ma: Maybe<&2, IntLib.Integer>, +mb: Maybe<&2, IntLib.Integer>) -> Bool:
  match ma mb:
    case Some{a} Some{b}: eval_cmp(op, a, b)
    case _ _: False{}

# Guarded VC check under accepted Q7 direction: for every actual server link (d, e)
# with d in disp_ext, checks `version(e) op version(d)` (so with CmpLe{},
# `server.version <= display.version`, equivalently `display.version >= server.version`).
# Absent server links are vacuously satisfied.
# [impl->req~formalcd-vc-semantics~1]
def guarded_vc_bool(+nu: Nat, +op: CmpOp,
    +disp_ext: FinLib.Vec(Bool, nu),
    +server_sp: Span.Span(nu, nu),
    +ver_sp: Span.Span(nu, nu),
    +int_r: FinIntReal<nu>) -> Bool:
  match server_sp:
    case Nil{}: True{}
    case Span.Link{d, e} <> rest:
      Bool.and(
        Logic.imp_bool(FinLib.get(Bool, nu, disp_ext, d),
          cmp_extracted(op,
            extract_fin_version(nu, ver_sp, int_r, e),
            extract_fin_version(nu, ver_sp, int_r, d))),
        guarded_vc_bool(nu, op, disp_ext, rest, ver_sp, int_r))

# Rejected reversed-prose VC direction (`display.version op server.version`, PDF p.18)
# retained solely for single-site mutation contrast in Wave 2.
# [impl->req~formalcd-vc-semantics~1]
def guarded_vc_reversed_bool(+nu: Nat, +op: CmpOp,
    +disp_ext: FinLib.Vec(Bool, nu),
    +server_sp: Span.Span(nu, nu),
    +ver_sp: Span.Span(nu, nu),
    +int_r: FinIntReal<nu>) -> Bool:
  match server_sp:
    case Nil{}: True{}
    case Span.Link{d, e} <> rest:
      Bool.and(
        Logic.imp_bool(FinLib.get(Bool, nu, disp_ext, d),
          cmp_extracted(op,
            extract_fin_version(nu, ver_sp, int_r, d),
            extract_fin_version(nu, ver_sp, int_r, e))),
        guarded_vc_reversed_bool(nu, op, disp_ext, rest, ver_sp, int_r))

def vec_bool_eq(+n: Nat, +a: FinLib.Vec(Bool, n), +b: FinLib.Vec(Bool, n)) -> Bool:
  match n:
    case 0n: True{}
    case 1n+p:
      match a b:
        case FinLib.Cell{ha, ta} FinLib.Cell{hb, tb}:
          Bool.and(Logic.bool_eq(ha, hb), vec_bool_eq(p, ta, tb))

def vc_inherited_links_bool(+nu: Nat, +op: CmpOp,
    +disp_ext: FinLib.Vec(Bool, nu),
    +server_sp: Span.Span(nu, nu),
    +ecu_ver_sp: Span.Span(nu, nu),
    +disp_ver_sp: Span.Span(nu, nu),
    +int_r: FinIntReal<nu>) -> Bool:
  match server_sp:
    case Nil{}: True{}
    case Span.Link{d, e} <> rest:
      Bool.and(
        Logic.imp_bool(FinLib.get(Bool, nu, disp_ext, d),
          cmp_extracted(op,
            extract_fin_version(nu, ecu_ver_sp, int_r, e),
            extract_fin_version(nu, disp_ver_sp, int_r, d))),
        vc_inherited_links_bool(nu, op, disp_ext, rest, ecu_ver_sp, disp_ver_sp, int_r))

# Full 4-arrow VC meaning over (server, i1, i2, version) with explicit integer-domain check
# (mirroring FormalCD/Telematics/VC.lean `VCMeaning`).
# [impl->req~formalcd-vc-semantics~1]
def vc_meaning_bool(+nu: Nat,
    +int_ext: FinLib.Vec(Bool, nu),
    +disp_ext: FinLib.Vec(Bool, nu),
    +server_sp: Span.Span(nu, nu),
    +i1_sp: Span.Span(nu, nu),
    +i2_sp: Span.Span(nu, nu),
    +ver_sp: Span.Span(nu, nu),
    +int_r: FinIntReal<nu>) -> Bool:
  Bool.and(
    vec_bool_eq(nu, int_ext, fin_int_is_int(nu, int_r)),
    vc_inherited_links_bool(nu, CmpLe{}, disp_ext, server_sp,
      Span.comp(nu, nu, nu, i1_sp, ver_sp),
      Span.comp(nu, nu, nu, i2_sp, ver_sp), int_r))

def vc_inherited_links_reversed_bool(+nu: Nat, +op: CmpOp,
    +disp_ext: FinLib.Vec(Bool, nu),
    +server_sp: Span.Span(nu, nu),
    +ecu_ver_sp: Span.Span(nu, nu),
    +disp_ver_sp: Span.Span(nu, nu),
    +int_r: FinIntReal<nu>) -> Bool:
  match server_sp:
    case Nil{}: True{}
    case Span.Link{d, e} <> rest:
      Bool.and(
        Logic.imp_bool(FinLib.get(Bool, nu, disp_ext, d),
          cmp_extracted(op,
            extract_fin_version(nu, disp_ver_sp, int_r, d),
            extract_fin_version(nu, ecu_ver_sp, int_r, e))),
        vc_inherited_links_reversed_bool(nu, op, disp_ext, rest, ecu_ver_sp, disp_ver_sp, int_r))

# Full 4-arrow reversed-prose VC meaning (rejected direction) for mutation contrast.
# [impl->req~formalcd-vc-semantics~1]
def vc_meaning_reversed_bool(+nu: Nat,
    +int_ext: FinLib.Vec(Bool, nu),
    +disp_ext: FinLib.Vec(Bool, nu),
    +server_sp: Span.Span(nu, nu),
    +i1_sp: Span.Span(nu, nu),
    +i2_sp: Span.Span(nu, nu),
    +ver_sp: Span.Span(nu, nu),
    +int_r: FinIntReal<nu>) -> Bool:
  Bool.and(
    vec_bool_eq(nu, int_ext, fin_int_is_int(nu, int_r)),
    vc_inherited_links_reversed_bool(nu, CmpLe{}, disp_ext, server_sp,
      Span.comp(nu, nu, nu, i1_sp, ver_sp),
      Span.comp(nu, nu, nu, i2_sp, ver_sp), int_r))

# Unserved displays satisfy guarded VC vacuously for all op, disp_ext, ver_sp, int_r.
# [proof->req~formalcd-vc-semantics~1]
def guarded_vc_vacuous_unserved(+nu: Nat, +op: CmpOp,
    +disp_ext: FinLib.Vec(Bool, nu),
    +ver_sp: Span.Span(nu, nu),
    +int_r: FinIntReal<nu>) ->
    {guarded_vc_bool(nu, op, disp_ext, Nil{}, ver_sp, int_r) == True{} : Bool}:
  {==}

# [proof->req~formalcd-vc-semantics~1]
def guarded_vc_reversed_vacuous_unserved(+nu: Nat, +op: CmpOp,
    +disp_ext: FinLib.Vec(Bool, nu),
    +ver_sp: Span.Span(nu, nu),
    +int_r: FinIntReal<nu>) ->
    {guarded_vc_reversed_bool(nu, op, disp_ext, Nil{}, ver_sp, int_r) == True{} : Bool}:
  {==}
