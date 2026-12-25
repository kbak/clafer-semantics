import Base
import ../../../Common/Logic.bend as Logic
import ./NextDistribution.bend as ND
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison
import ./LAWS.bend as Laws

# All proofs mentioning `Candidate` live here so mutating `Candidate.extract_common_next`
# keeps all non-proof modules well-typed and fails first at
# `Laws.extract_common_next_def_sound` alongside `Laws.extract_common_next_sound`.

def maybe_is_some(+m: Maybe<&2, ND.Form>) -> Data:
  match m:
    case None{}: Empty
    case Some{_}: Unit

def none_eq_some_absurd(+x: ND.Form, h: {None{} == Some{x} : Maybe<&2, ND.Form>}, -R: Type) -> R:
  +e: Empty =
    (%Equal.sym(Maybe<&2, ND.Form>, None{}, Some{x}, h) : maybe_is_some(_)
     Unit{})
  Empty.absurd(R, e)

def some_val(+fallback: ND.Form, +m: Maybe<&2, ND.Form>) -> ND.Form:
  match m:
    case None{}: fallback
    case Some{x}: x

def some_inj(+a: ND.Form, +b: ND.Form, h: {Some{a} == Some{b} : Maybe<&2, ND.Form>}) ->
    {a == b : ND.Form}:
  Equal.cong(Maybe<&2, ND.Form>, ND.Form, m => some_val(a, m), Some{a}, Some{b}, h)

def imp_bool_cong(+p: Bool, +a: Bool, +b: Bool, h: {a == b : Bool}) ->
    {Logic.imp_bool(p, a) == Logic.imp_bool(p, b) : Bool}:
  %h : {Logic.imp_bool(p, a) == Logic.imp_bool(p, _) : Bool}
  {==}

def signed_bin_cong(+op: ND.BinOp, +s: Bool,
    +at1: Bool, +at2: Bool, +af1: Bool, +af2: Bool,
    +bt1: Bool, +bt2: Bool, +bf1: Bool, +bf2: Bool,
    hat: {at1 == at2 : Bool}, haf: {af1 == af2 : Bool},
    hbt: {bt1 == bt2 : Bool}, hbf: {bf1 == bf2 : Bool}) ->
    {ND.signed_bin(op, s, at1, af1, bt1, bf1) ==
     ND.signed_bin(op, s, at2, af2, bt2, bf2) : Bool}:
  %hat : {ND.signed_bin(op, s, at1, af1, bt1, bf1) == ND.signed_bin(op, s, _, af2, bt2, bf2) : Bool}
  %haf : {ND.signed_bin(op, s, at1, af1, bt1, bf1) == ND.signed_bin(op, s, at1, _, bt2, bf2) : Bool}
  %hbt : {ND.signed_bin(op, s, at1, af1, bt1, bf1) == ND.signed_bin(op, s, at1, af1, _, bf2) : Bool}
  %hbf : {ND.signed_bin(op, s, at1, af1, bt1, bf1) == ND.signed_bin(op, s, at1, af1, bt1, _) : Bool}
  {==}

def signed_ite_cong(+s: Bool,
    +ct1: Bool, +ct2: Bool, +cf1: Bool, +cf2: Bool,
    +at1: Bool, +at2: Bool, +af1: Bool, +af2: Bool,
    +bt1: Bool, +bt2: Bool, +bf1: Bool, +bf2: Bool,
    hct: {ct1 == ct2 : Bool}, hcf: {cf1 == cf2 : Bool},
    hat: {at1 == at2 : Bool}, haf: {af1 == af2 : Bool},
    hbt: {bt1 == bt2 : Bool}, hbf: {bf1 == bf2 : Bool}) ->
    {ND.signed_ite(s, ct1, cf1, at1, af1, bt1, bf1) ==
     ND.signed_ite(s, ct2, cf2, at2, af2, bt2, bf2) : Bool}:
  %hct : {ND.signed_ite(s, ct1, cf1, at1, af1, bt1, bf1) == ND.signed_ite(s, _, cf2, at2, af2, bt2, bf2) : Bool}
  %hcf : {ND.signed_ite(s, ct1, cf1, at1, af1, bt1, bf1) == ND.signed_ite(s, ct1, _, at2, af2, bt2, bf2) : Bool}
  %hat : {ND.signed_ite(s, ct1, cf1, at1, af1, bt1, bf1) == ND.signed_ite(s, ct1, cf1, _, af2, bt2, bf2) : Bool}
  %haf : {ND.signed_ite(s, ct1, cf1, at1, af1, bt1, bf1) == ND.signed_ite(s, ct1, cf1, at1, _, bt2, bf2) : Bool}
  %hbt : {ND.signed_ite(s, ct1, cf1, at1, af1, bt1, bf1) == ND.signed_ite(s, ct1, cf1, at1, af1, _, bf2) : Bool}
  %hbf : {ND.signed_ite(s, ct1, cf1, at1, af1, bt1, bf1) == ND.signed_ite(s, ct1, cf1, at1, af1, bt1, _) : Bool}
  {==}

def rebuild_inc_depth(+r: Candidate.DepthResult) ->
    {Candidate.rebuild_res(Candidate.inc_depth(r)) == ND.FNext{Candidate.rebuild_res(r)} : ND.Form}:
  match r:
    case Candidate.DepthRes{_, _}: {==}

# Clean parameter-only inversion lemmas for `map_not`, `map_bin`, `map_ite`.
def map_not_arg_eq(+ma: Maybe<&2, ND.Form>, +inner: ND.Form,
    h: {Candidate.map_not(ma) == Some{inner} : Maybe<&2, ND.Form>}) ->
    {ma == Some{some_val(inner, ma)} : Maybe<&2, ND.Form>}:
  match ma:
    case None{}: none_eq_some_absurd(inner, h, {None{} == Some{inner} : Maybe<&2, ND.Form>})
    case Some{_}: {==}

def map_not_inner_eq(+ma: Maybe<&2, ND.Form>, +inner: ND.Form,
    h: {Candidate.map_not(ma) == Some{inner} : Maybe<&2, ND.Form>}) ->
    {ND.FNot{some_val(inner, ma)} == inner : ND.Form}:
  match ma:
    case None{}: none_eq_some_absurd(inner, h, {ND.FNot{inner} == inner : ND.Form})
    case Some{a1}: some_inj(ND.FNot{a1}, inner, h)

def map_bin_arg1_eq(+ma: Maybe<&2, ND.Form>, +mb: Maybe<&2, ND.Form>,
    +op: ND.BinOp, +inner: ND.Form,
    h: {Candidate.map_bin(op, ma, mb) == Some{inner} : Maybe<&2, ND.Form>}) ->
    {ma == Some{some_val(inner, ma)} : Maybe<&2, ND.Form>}:
  match ma mb:
    case None{} _: none_eq_some_absurd(inner, h, {None{} == Some{inner} : Maybe<&2, ND.Form>})
    case Some{_} None{}: {==}
    case Some{_} Some{_}: {==}

def map_bin_arg2_eq(+ma: Maybe<&2, ND.Form>, +mb: Maybe<&2, ND.Form>,
    +op: ND.BinOp, +inner: ND.Form,
    h: {Candidate.map_bin(op, ma, mb) == Some{inner} : Maybe<&2, ND.Form>}) ->
    {mb == Some{some_val(inner, mb)} : Maybe<&2, ND.Form>}:
  match ma mb:
    case None{} _: none_eq_some_absurd(inner, h, {mb == Some{some_val(inner, mb)} : Maybe<&2, ND.Form>})
    case Some{_} None{}: none_eq_some_absurd(inner, h, {None{} == Some{inner} : Maybe<&2, ND.Form>})
    case Some{_} Some{_}: {==}

def map_bin_inner_eq(+ma: Maybe<&2, ND.Form>, +mb: Maybe<&2, ND.Form>,
    +op: ND.BinOp, +inner: ND.Form,
    h: {Candidate.map_bin(op, ma, mb) == Some{inner} : Maybe<&2, ND.Form>}) ->
    {ND.FBin{op, some_val(inner, ma), some_val(inner, mb)} == inner : ND.Form}:
  match ma mb:
    case None{} _:
      none_eq_some_absurd(inner, h, {ND.FBin{op, inner, some_val(inner, mb)} == inner : ND.Form})
    case Some{a1} None{}:
      none_eq_some_absurd(inner, h, {ND.FBin{op, a1, inner} == inner : ND.Form})
    case Some{a1} Some{b1}: some_inj(ND.FBin{op, a1, b1}, inner, h)

def map_ite_arg1_eq(+mc: Maybe<&2, ND.Form>, +ma: Maybe<&2, ND.Form>, +mb: Maybe<&2, ND.Form>,
    +inner: ND.Form,
    h: {Candidate.map_ite(mc, ma, mb) == Some{inner} : Maybe<&2, ND.Form>}) ->
    {mc == Some{some_val(inner, mc)} : Maybe<&2, ND.Form>}:
  match mc ma mb:
    case None{} _ _: none_eq_some_absurd(inner, h, {None{} == Some{inner} : Maybe<&2, ND.Form>})
    case Some{c1} None{} _: {==}
    case Some{c1} Some{_} None{}: {==}
    case Some{c1} Some{_} Some{_}: {==}

def map_ite_arg2_eq(+mc: Maybe<&2, ND.Form>, +ma: Maybe<&2, ND.Form>, +mb: Maybe<&2, ND.Form>,
    +inner: ND.Form,
    h: {Candidate.map_ite(mc, ma, mb) == Some{inner} : Maybe<&2, ND.Form>}) ->
    {ma == Some{some_val(inner, ma)} : Maybe<&2, ND.Form>}:
  match mc ma mb:
    case None{} _ _: none_eq_some_absurd(inner, h, {ma == Some{some_val(inner, ma)} : Maybe<&2, ND.Form>})
    case Some{_} None{} _: none_eq_some_absurd(inner, h, {None{} == Some{inner} : Maybe<&2, ND.Form>})
    case Some{_} Some{_} None{}: {==}
    case Some{_} Some{_} Some{_}: {==}

def map_ite_arg3_eq(+mc: Maybe<&2, ND.Form>, +ma: Maybe<&2, ND.Form>, +mb: Maybe<&2, ND.Form>,
    +inner: ND.Form,
    h: {Candidate.map_ite(mc, ma, mb) == Some{inner} : Maybe<&2, ND.Form>}) ->
    {mb == Some{some_val(inner, mb)} : Maybe<&2, ND.Form>}:
  match mc ma mb:
    case None{} _ _: none_eq_some_absurd(inner, h, {mb == Some{some_val(inner, mb)} : Maybe<&2, ND.Form>})
    case Some{_} None{} _: none_eq_some_absurd(inner, h, {mb == Some{some_val(inner, mb)} : Maybe<&2, ND.Form>})
    case Some{_} Some{_} None{}: none_eq_some_absurd(inner, h, {None{} == Some{inner} : Maybe<&2, ND.Form>})
    case Some{_} Some{_} Some{_}: {==}

def map_ite_inner_eq(+mc: Maybe<&2, ND.Form>, +ma: Maybe<&2, ND.Form>, +mb: Maybe<&2, ND.Form>,
    +inner: ND.Form,
    h: {Candidate.map_ite(mc, ma, mb) == Some{inner} : Maybe<&2, ND.Form>}) ->
    {ND.FIte{some_val(inner, mc), some_val(inner, ma), some_val(inner, mb)} == inner : ND.Form}:
  match mc ma mb:
    case None{} _ _:
      none_eq_some_absurd(inner, h,
        {ND.FIte{inner, some_val(inner, ma), some_val(inner, mb)} == inner : ND.Form})
    case Some{c1} None{} _:
      none_eq_some_absurd(inner, h,
        {ND.FIte{c1, inner, some_val(inner, mb)} == inner : ND.Form})
    case Some{c1} Some{a1} None{}:
      none_eq_some_absurd(inner, h,
        {ND.FIte{c1, a1, inner} == inner : ND.Form})
    case Some{c1} Some{a1} Some{b1}: some_inj(ND.FIte{c1, a1, b1}, inner, h)

# ---------------------------------------------------------------------------
# Universal soundness of `Candidate.extract_common_next` (Defined + Denote)
# ---------------------------------------------------------------------------

# [proof->req~behavioral-reference-atoms~1]
def Laws.extract_common_next_def_sound(f, inner, tr, env, t, h):
  match f:
    case ND.FNext{a}:
      +heq: {a == inner : ND.Form} = some_inj(a, inner, h)
      %heq : {ND.eval_def(ND.FNext{a}, tr, env, t) == ND.eval_def(ND.FNext{_}, tr, env, t) : Bool}
      {==}
    case ND.FNot{a}:
      +ma: Maybe<&2, ND.Form> = Candidate.extract_common_next(a)
      +a1: ND.Form = some_val(inner, ma)
      +hma: {ma == Some{a1} : Maybe<&2, ND.Form>} = map_not_arg_eq(ma, inner, h)
      +heq: {ND.FNot{a1} == inner : ND.Form} = map_not_inner_eq(ma, inner, h)
      %heq : {ND.eval_def(ND.FNot{a}, tr, env, t) == ND.eval_def(ND.FNext{_}, tr, env, t) : Bool}
      Laws.extract_common_next_def_sound(a, a1, tr, env, t, hma)
    case ND.FBin{op, a, b}:
      +ma: Maybe<&2, ND.Form> = Candidate.extract_common_next(a)
      +mb: Maybe<&2, ND.Form> = Candidate.extract_common_next(b)
      +a1: ND.Form = some_val(inner, ma)
      +b1: ND.Form = some_val(inner, mb)
      +hma: {ma == Some{a1} : Maybe<&2, ND.Form>} = map_bin_arg1_eq(ma, mb, op, inner, h)
      +hmb: {mb == Some{b1} : Maybe<&2, ND.Form>} = map_bin_arg2_eq(ma, mb, op, inner, h)
      +heq: {ND.FBin{op, a1, b1} == inner : ND.Form} = map_bin_inner_eq(ma, mb, op, inner, h)
      %heq : {ND.eval_def(ND.FBin{op, a, b}, tr, env, t) == ND.eval_def(ND.FNext{_}, tr, env, t) : Bool}
      Equal.trans(Bool,
        ND.eval_def(ND.FBin{op, a, b}, tr, env, t),
        ND.eval_def(ND.FBin{op, ND.FNext{a1}, ND.FNext{b1}}, tr, env, t),
        ND.eval_def(ND.FNext{ND.FBin{op, a1, b1}}, tr, env, t),
        ND.bool_and_cong(
          ND.eval_def(a, tr, env, t), ND.eval_def(ND.FNext{a1}, tr, env, t),
          ND.eval_def(b, tr, env, t), ND.eval_def(ND.FNext{b1}, tr, env, t),
          Laws.extract_common_next_def_sound(a, a1, tr, env, t, hma),
          Laws.extract_common_next_def_sound(b, b1, tr, env, t, hmb)),
        ND.bin_next_def_eq(op, tr, env, t, a1, b1))
    case ND.FIte{c, a, b}:
      +mc: Maybe<&2, ND.Form> = Candidate.extract_common_next(c)
      +ma: Maybe<&2, ND.Form> = Candidate.extract_common_next(a)
      +mb: Maybe<&2, ND.Form> = Candidate.extract_common_next(b)
      +c1: ND.Form = some_val(inner, mc)
      +a1: ND.Form = some_val(inner, ma)
      +b1: ND.Form = some_val(inner, mb)
      +hmc: {mc == Some{c1} : Maybe<&2, ND.Form>} = map_ite_arg1_eq(mc, ma, mb, inner, h)
      +hma: {ma == Some{a1} : Maybe<&2, ND.Form>} = map_ite_arg2_eq(mc, ma, mb, inner, h)
      +hmb: {mb == Some{b1} : Maybe<&2, ND.Form>} = map_ite_arg3_eq(mc, ma, mb, inner, h)
      +heq: {ND.FIte{c1, a1, b1} == inner : ND.Form} = map_ite_inner_eq(mc, ma, mb, inner, h)
      %heq : {ND.eval_def(ND.FIte{c, a, b}, tr, env, t) == ND.eval_def(ND.FNext{_}, tr, env, t) : Bool}
      Equal.trans(Bool,
        ND.eval_def(ND.FIte{c, a, b}, tr, env, t),
        ND.eval_def(ND.FIte{ND.FNext{c1}, ND.FNext{a1}, ND.FNext{b1}}, tr, env, t),
        ND.eval_def(ND.FNext{ND.FIte{c1, a1, b1}}, tr, env, t),
        ND.bool_and_cong(
          ND.eval_def(c, tr, env, t), ND.eval_def(ND.FNext{c1}, tr, env, t),
          Bool.and(ND.eval_def(a, tr, env, t), ND.eval_def(b, tr, env, t)),
          Bool.and(ND.eval_def(ND.FNext{a1}, tr, env, t), ND.eval_def(ND.FNext{b1}, tr, env, t)),
          Laws.extract_common_next_def_sound(c, c1, tr, env, t, hmc),
          ND.bool_and_cong(
            ND.eval_def(a, tr, env, t), ND.eval_def(ND.FNext{a1}, tr, env, t),
            ND.eval_def(b, tr, env, t), ND.eval_def(ND.FNext{b1}, tr, env, t),
            Laws.extract_common_next_def_sound(a, a1, tr, env, t, hma),
            Laws.extract_common_next_def_sound(b, b1, tr, env, t, hmb))),
        ND.ite_next_def_eq(tr, env, t, c1, a1, b1))
    case ND.FLetDom{body}:
      none_eq_some_absurd(inner, h,
        {ND.eval_def(ND.FLetDom{body}, tr, env, t) == ND.eval_def(ND.FNext{inner}, tr, env, t) : Bool})
    case ND.FTruth{}:
      none_eq_some_absurd(inner, h,
        {ND.eval_def(ND.FTruth{}, tr, env, t) == ND.eval_def(ND.FNext{inner}, tr, env, t) : Bool})
    case ND.FAtomP{}:
      none_eq_some_absurd(inner, h,
        {ND.eval_def(ND.FAtomP{}, tr, env, t) == ND.eval_def(ND.FNext{inner}, tr, env, t) : Bool})
    case ND.FAtomQ{}:
      none_eq_some_absurd(inner, h,
        {ND.eval_def(ND.FAtomQ{}, tr, env, t) == ND.eval_def(ND.FNext{inner}, tr, env, t) : Bool})
    case ND.FVarEq{target}:
      none_eq_some_absurd(inner, h,
        {ND.eval_def(ND.FVarEq{target}, tr, env, t) == ND.eval_def(ND.FNext{inner}, tr, env, t) : Bool})
    case ND.FAlways{a}:
      none_eq_some_absurd(inner, h,
        {ND.eval_def(ND.FAlways{a}, tr, env, t) == ND.eval_def(ND.FNext{inner}, tr, env, t) : Bool})
    case ND.FEvent{a}:
      none_eq_some_absurd(inner, h,
        {ND.eval_def(ND.FEvent{a}, tr, env, t) == ND.eval_def(ND.FNext{inner}, tr, env, t) : Bool})
    case ND.FPrev{a}:
      none_eq_some_absurd(inner, h,
        {ND.eval_def(ND.FPrev{a}, tr, env, t) == ND.eval_def(ND.FNext{inner}, tr, env, t) : Bool})
    case ND.FInitially{a}:
      none_eq_some_absurd(inner, h,
        {ND.eval_def(ND.FInitially{a}, tr, env, t) == ND.eval_def(ND.FNext{inner}, tr, env, t) : Bool})
    case ND.FAllDom{body}:
      none_eq_some_absurd(inner, h,
        {ND.eval_def(ND.FAllDom{body}, tr, env, t) == ND.eval_def(ND.FNext{inner}, tr, env, t) : Bool})
    case ND.FSomeDom{body}:
      none_eq_some_absurd(inner, h,
        {ND.eval_def(ND.FSomeDom{body}, tr, env, t) == ND.eval_def(ND.FNext{inner}, tr, env, t) : Bool})

# [proof->req~behavioral-formula-denotation~1]
# [proof->req~behavioral-signed-normalization~1]
def Laws.extract_common_next_denote_sound(f, inner, tr, env, t, s, h):
  match f:
    case ND.FNext{a}:
      +heq: {a == inner : ND.Form} = some_inj(a, inner, h)
      %heq : {ND.eval_denote(ND.FNext{a}, tr, env, t, s) == ND.eval_denote(ND.FNext{_}, tr, env, t, s) : Bool}
      {==}
    case ND.FNot{a}:
      +ma: Maybe<&2, ND.Form> = Candidate.extract_common_next(a)
      +a1: ND.Form = some_val(inner, ma)
      +hma: {ma == Some{a1} : Maybe<&2, ND.Form>} = map_not_arg_eq(ma, inner, h)
      +heq: {ND.FNot{a1} == inner : ND.Form} = map_not_inner_eq(ma, inner, h)
      %heq : {ND.eval_denote(ND.FNot{a}, tr, env, t, s) == ND.eval_denote(ND.FNext{_}, tr, env, t, s) : Bool}
      Laws.extract_common_next_denote_sound(a, a1, tr, env, t, Bool.not(s), hma)
    case ND.FBin{op, a, b}:
      +ma: Maybe<&2, ND.Form> = Candidate.extract_common_next(a)
      +mb: Maybe<&2, ND.Form> = Candidate.extract_common_next(b)
      +a1: ND.Form = some_val(inner, ma)
      +b1: ND.Form = some_val(inner, mb)
      +hma: {ma == Some{a1} : Maybe<&2, ND.Form>} = map_bin_arg1_eq(ma, mb, op, inner, h)
      +hmb: {mb == Some{b1} : Maybe<&2, ND.Form>} = map_bin_arg2_eq(ma, mb, op, inner, h)
      +heq: {ND.FBin{op, a1, b1} == inner : ND.Form} = map_bin_inner_eq(ma, mb, op, inner, h)
      %heq : {ND.eval_denote(ND.FBin{op, a, b}, tr, env, t, s) == ND.eval_denote(ND.FNext{_}, tr, env, t, s) : Bool}
      Equal.trans(Bool,
        ND.eval_denote(ND.FBin{op, a, b}, tr, env, t, s),
        ND.eval_denote(ND.FBin{op, ND.FNext{a1}, ND.FNext{b1}}, tr, env, t, s),
        ND.eval_denote(ND.FNext{ND.FBin{op, a1, b1}}, tr, env, t, s),
        signed_bin_cong(op, s,
          ND.eval_denote(a, tr, env, t, True{}), ND.eval_denote(ND.FNext{a1}, tr, env, t, True{}),
          ND.eval_denote(a, tr, env, t, False{}), ND.eval_denote(ND.FNext{a1}, tr, env, t, False{}),
          ND.eval_denote(b, tr, env, t, True{}), ND.eval_denote(ND.FNext{b1}, tr, env, t, True{}),
          ND.eval_denote(b, tr, env, t, False{}), ND.eval_denote(ND.FNext{b1}, tr, env, t, False{}),
          Laws.extract_common_next_denote_sound(a, a1, tr, env, t, True{}, hma),
          Laws.extract_common_next_denote_sound(a, a1, tr, env, t, False{}, hma),
          Laws.extract_common_next_denote_sound(b, b1, tr, env, t, True{}, hmb),
          Laws.extract_common_next_denote_sound(b, b1, tr, env, t, False{}, hmb)),
        ND.bin_next_denote_eq(op, tr, env, t, s, a1, b1))
    case ND.FIte{c, a, b}:
      +mc: Maybe<&2, ND.Form> = Candidate.extract_common_next(c)
      +ma: Maybe<&2, ND.Form> = Candidate.extract_common_next(a)
      +mb: Maybe<&2, ND.Form> = Candidate.extract_common_next(b)
      +c1: ND.Form = some_val(inner, mc)
      +a1: ND.Form = some_val(inner, ma)
      +b1: ND.Form = some_val(inner, mb)
      +hmc: {mc == Some{c1} : Maybe<&2, ND.Form>} = map_ite_arg1_eq(mc, ma, mb, inner, h)
      +hma: {ma == Some{a1} : Maybe<&2, ND.Form>} = map_ite_arg2_eq(mc, ma, mb, inner, h)
      +hmb: {mb == Some{b1} : Maybe<&2, ND.Form>} = map_ite_arg3_eq(mc, ma, mb, inner, h)
      +heq: {ND.FIte{c1, a1, b1} == inner : ND.Form} = map_ite_inner_eq(mc, ma, mb, inner, h)
      %heq : {ND.eval_denote(ND.FIte{c, a, b}, tr, env, t, s) == ND.eval_denote(ND.FNext{_}, tr, env, t, s) : Bool}
      Equal.trans(Bool,
        ND.eval_denote(ND.FIte{c, a, b}, tr, env, t, s),
        ND.eval_denote(ND.FIte{ND.FNext{c1}, ND.FNext{a1}, ND.FNext{b1}}, tr, env, t, s),
        ND.eval_denote(ND.FNext{ND.FIte{c1, a1, b1}}, tr, env, t, s),
        signed_ite_cong(s,
          ND.eval_denote(c, tr, env, t, True{}), ND.eval_denote(ND.FNext{c1}, tr, env, t, True{}),
          ND.eval_denote(c, tr, env, t, False{}), ND.eval_denote(ND.FNext{c1}, tr, env, t, False{}),
          ND.eval_denote(a, tr, env, t, True{}), ND.eval_denote(ND.FNext{a1}, tr, env, t, True{}),
          ND.eval_denote(a, tr, env, t, False{}), ND.eval_denote(ND.FNext{a1}, tr, env, t, False{}),
          ND.eval_denote(b, tr, env, t, True{}), ND.eval_denote(ND.FNext{b1}, tr, env, t, True{}),
          ND.eval_denote(b, tr, env, t, False{}), ND.eval_denote(ND.FNext{b1}, tr, env, t, False{}),
          Laws.extract_common_next_denote_sound(c, c1, tr, env, t, True{}, hmc),
          Laws.extract_common_next_denote_sound(c, c1, tr, env, t, False{}, hmc),
          Laws.extract_common_next_denote_sound(a, a1, tr, env, t, True{}, hma),
          Laws.extract_common_next_denote_sound(a, a1, tr, env, t, False{}, hma),
          Laws.extract_common_next_denote_sound(b, b1, tr, env, t, True{}, hmb),
          Laws.extract_common_next_denote_sound(b, b1, tr, env, t, False{}, hmb)),
        ND.ite_next_denote_eq(tr, env, t, s, c1, a1, b1))
    case ND.FLetDom{body}:
      none_eq_some_absurd(inner, h,
        {ND.eval_denote(ND.FLetDom{body}, tr, env, t, s) == ND.eval_denote(ND.FNext{inner}, tr, env, t, s) : Bool})
    case ND.FTruth{}:
      none_eq_some_absurd(inner, h,
        {ND.eval_denote(ND.FTruth{}, tr, env, t, s) == ND.eval_denote(ND.FNext{inner}, tr, env, t, s) : Bool})
    case ND.FAtomP{}:
      none_eq_some_absurd(inner, h,
        {ND.eval_denote(ND.FAtomP{}, tr, env, t, s) == ND.eval_denote(ND.FNext{inner}, tr, env, t, s) : Bool})
    case ND.FAtomQ{}:
      none_eq_some_absurd(inner, h,
        {ND.eval_denote(ND.FAtomQ{}, tr, env, t, s) == ND.eval_denote(ND.FNext{inner}, tr, env, t, s) : Bool})
    case ND.FVarEq{target}:
      none_eq_some_absurd(inner, h,
        {ND.eval_denote(ND.FVarEq{target}, tr, env, t, s) == ND.eval_denote(ND.FNext{inner}, tr, env, t, s) : Bool})
    case ND.FAlways{a}:
      none_eq_some_absurd(inner, h,
        {ND.eval_denote(ND.FAlways{a}, tr, env, t, s) == ND.eval_denote(ND.FNext{inner}, tr, env, t, s) : Bool})
    case ND.FEvent{a}:
      none_eq_some_absurd(inner, h,
        {ND.eval_denote(ND.FEvent{a}, tr, env, t, s) == ND.eval_denote(ND.FNext{inner}, tr, env, t, s) : Bool})
    case ND.FPrev{a}:
      none_eq_some_absurd(inner, h,
        {ND.eval_denote(ND.FPrev{a}, tr, env, t, s) == ND.eval_denote(ND.FNext{inner}, tr, env, t, s) : Bool})
    case ND.FInitially{a}:
      none_eq_some_absurd(inner, h,
        {ND.eval_denote(ND.FInitially{a}, tr, env, t, s) == ND.eval_denote(ND.FNext{inner}, tr, env, t, s) : Bool})
    case ND.FAllDom{body}:
      none_eq_some_absurd(inner, h,
        {ND.eval_denote(ND.FAllDom{body}, tr, env, t, s) == ND.eval_denote(ND.FNext{inner}, tr, env, t, s) : Bool})
    case ND.FSomeDom{body}:
      none_eq_some_absurd(inner, h,
        {ND.eval_denote(ND.FSomeDom{body}, tr, env, t, s) == ND.eval_denote(ND.FNext{inner}, tr, env, t, s) : Bool})

# ---------------------------------------------------------------------------
# Universal soundness of iterated `extract_next_depth_go` (Defined + Denote)
# ---------------------------------------------------------------------------

def extract_depth_def_go(+fuel: Nat, +m: Maybe<&2, ND.Form>, +f: ND.Form,
    +tr: ND.Trace, +env: List<&2, Nat>, +t: Nat,
    hm: {Candidate.extract_common_next(f) == m : Maybe<&2, ND.Form>}) ->
    {ND.eval_def(f, tr, env, t) ==
     ND.eval_def(Candidate.rebuild_res(Candidate.extract_next_depth_go(fuel, m, f)), tr, env, t) : Bool}:
  match fuel:
    case 0n: {==}
    case 1n+fp:
      match m:
        case None{}: {==}
        case Some{inner}:
          +hstep: {ND.eval_def(f, tr, env, t) == ND.eval_def(ND.FNext{inner}, tr, env, t) : Bool} =
            Laws.extract_common_next_def_sound(f, inner, tr, env, t, hm)
          +hih: {ND.eval_def(inner, tr, env, 1n+t) ==
                 ND.eval_def(Candidate.rebuild_res(
                   Candidate.extract_next_depth_go(fp, Candidate.extract_common_next(inner), inner)),
                   tr, env, 1n+t) : Bool} =
            extract_depth_def_go(fp, Candidate.extract_common_next(inner), inner, tr, env, 1n+t, {==})
          +hnext: {ND.eval_def(ND.FNext{inner}, tr, env, t) ==
                   ND.eval_def(ND.FNext{Candidate.rebuild_res(
                     Candidate.extract_next_depth_go(fp, Candidate.extract_common_next(inner), inner))},
                     tr, env, t) : Bool} =
            imp_bool_cong(ND.parent_at(tr, 1n+t),
              ND.eval_def(inner, tr, env, 1n+t),
              ND.eval_def(Candidate.rebuild_res(
                Candidate.extract_next_depth_go(fp, Candidate.extract_common_next(inner), inner)),
                tr, env, 1n+t), hih)
          +hreb: {Candidate.rebuild_res(Candidate.inc_depth(
                    Candidate.extract_next_depth_go(fp, Candidate.extract_common_next(inner), inner))) ==
                  ND.FNext{Candidate.rebuild_res(
                    Candidate.extract_next_depth_go(fp, Candidate.extract_common_next(inner), inner))} : ND.Form} =
            rebuild_inc_depth(
              Candidate.extract_next_depth_go(fp, Candidate.extract_common_next(inner), inner))
          %Equal.sym(ND.Form,
            Candidate.rebuild_res(Candidate.inc_depth(
              Candidate.extract_next_depth_go(fp, Candidate.extract_common_next(inner), inner))),
            ND.FNext{Candidate.rebuild_res(
              Candidate.extract_next_depth_go(fp, Candidate.extract_common_next(inner), inner))}, hreb) :
            {ND.eval_def(f, tr, env, t) == ND.eval_def(_, tr, env, t) : Bool}
          Equal.trans(Bool,
            ND.eval_def(f, tr, env, t),
            ND.eval_def(ND.FNext{inner}, tr, env, t),
            ND.eval_def(ND.FNext{Candidate.rebuild_res(
              Candidate.extract_next_depth_go(fp, Candidate.extract_common_next(inner), inner))},
              tr, env, t),
            hstep, hnext)

def extract_depth_denote_go(+fuel: Nat, +m: Maybe<&2, ND.Form>, +f: ND.Form,
    +tr: ND.Trace, +env: List<&2, Nat>, +t: Nat, +s: Bool,
    hm: {Candidate.extract_common_next(f) == m : Maybe<&2, ND.Form>}) ->
    {ND.eval_denote(f, tr, env, t, s) ==
     ND.eval_denote(Candidate.rebuild_res(Candidate.extract_next_depth_go(fuel, m, f)), tr, env, t, s) : Bool}:
  match fuel:
    case 0n: {==}
    case 1n+fp:
      match m:
        case None{}: {==}
        case Some{inner}:
          +hstep: {ND.eval_denote(f, tr, env, t, s) == ND.eval_denote(ND.FNext{inner}, tr, env, t, s) : Bool} =
            Laws.extract_common_next_denote_sound(f, inner, tr, env, t, s, hm)
          +hih: {ND.eval_denote(inner, tr, env, 1n+t, s) ==
                 ND.eval_denote(Candidate.rebuild_res(
                   Candidate.extract_next_depth_go(fp, Candidate.extract_common_next(inner), inner)),
                   tr, env, 1n+t, s) : Bool} =
            extract_depth_denote_go(fp, Candidate.extract_common_next(inner), inner, tr, env, 1n+t, s, {==})
          +hnext: {ND.eval_denote(ND.FNext{inner}, tr, env, t, s) ==
                   ND.eval_denote(ND.FNext{Candidate.rebuild_res(
                     Candidate.extract_next_depth_go(fp, Candidate.extract_common_next(inner), inner))},
                     tr, env, t, s) : Bool} =
            imp_bool_cong(ND.parent_at(tr, 1n+t),
              ND.eval_denote(inner, tr, env, 1n+t, s),
              ND.eval_denote(Candidate.rebuild_res(
                Candidate.extract_next_depth_go(fp, Candidate.extract_common_next(inner), inner)),
                tr, env, 1n+t, s), hih)
          +hreb: {Candidate.rebuild_res(Candidate.inc_depth(
                    Candidate.extract_next_depth_go(fp, Candidate.extract_common_next(inner), inner))) ==
                  ND.FNext{Candidate.rebuild_res(
                    Candidate.extract_next_depth_go(fp, Candidate.extract_common_next(inner), inner))} : ND.Form} =
            rebuild_inc_depth(
              Candidate.extract_next_depth_go(fp, Candidate.extract_common_next(inner), inner))
          %Equal.sym(ND.Form,
            Candidate.rebuild_res(Candidate.inc_depth(
              Candidate.extract_next_depth_go(fp, Candidate.extract_common_next(inner), inner))),
            ND.FNext{Candidate.rebuild_res(
              Candidate.extract_next_depth_go(fp, Candidate.extract_common_next(inner), inner))}, hreb) :
            {ND.eval_denote(f, tr, env, t, s) == ND.eval_denote(_, tr, env, t, s) : Bool}
          Equal.trans(Bool,
            ND.eval_denote(f, tr, env, t, s),
            ND.eval_denote(ND.FNext{inner}, tr, env, t, s),
            ND.eval_denote(ND.FNext{Candidate.rebuild_res(
              Candidate.extract_next_depth_go(fp, Candidate.extract_common_next(inner), inner))},
              tr, env, t, s),
            hstep, hnext)

# ---------------------------------------------------------------------------
# Law implementations
# ---------------------------------------------------------------------------

# [proof->req~behavioral-formula-denotation~1]
def Laws.not_next_sat_eq(tr, env, t, s, a):
  {==}

# [proof->req~behavioral-formula-denotation~1]
def Laws.bin_next_sat_eq(op, tr, env, t, s, a, b):
  ND.bin_next_sat_eq(op, tr, env, t, s, a, b)

# [proof->req~behavioral-formula-denotation~1]
def Laws.ite_next_sat_eq(tr, env, t, s, c, a, b):
  ND.ite_next_sat_eq(tr, env, t, s, c, a, b)

# [proof->req~behavioral-formula-denotation~1]
def Laws.or_next_eq_not_imp_next(tr, env, t, s, p, a):
  ND.or_next_eq_not_imp_next(tr, env, t, s, p, a)

# [proof->req~behavioral-signed-normalization~1]
def Laws.denote_polarity_cover(f, tr, env, t):
  ND.denote_polarity_cover(f, tr, env, t)

# [proof->req~behavioral-formula-denotation~1]
def Laws.extract_common_next_sound(f, inner, tr, env, t, s, h):
  ND.bool_and_cong(
    ND.eval_def(f, tr, env, t), ND.eval_def(ND.FNext{inner}, tr, env, t),
    ND.eval_denote(f, tr, env, t, s), ND.eval_denote(ND.FNext{inner}, tr, env, t, s),
    Laws.extract_common_next_def_sound(f, inner, tr, env, t, h),
    Laws.extract_common_next_denote_sound(f, inner, tr, env, t, s, h))

# [proof->req~behavioral-formula-denotation~1]
def Laws.extract_next_depth_sound(fuel, f, tr, env, t, s):
  ND.bool_and_cong(
    ND.eval_def(f, tr, env, t), ND.eval_def(Candidate.rebuild_extracted(fuel, f), tr, env, t),
    ND.eval_denote(f, tr, env, t, s), ND.eval_denote(Candidate.rebuild_extracted(fuel, f), tr, env, t, s),
    extract_depth_def_go(fuel, Candidate.extract_common_next(f), f, tr, env, t, {==}),
    extract_depth_denote_go(fuel, Candidate.extract_common_next(f), f, tr, env, t, s, {==}))

# [proof->req~behavioral-formula-denotation~1]
def Laws.mutable_let_breaks_next_pull():
  {==}

# [proof->req~behavioral-formula-denotation~1]
def Laws.mutable_quant_breaks_next_pull():
  {==}

# [proof->req~behavioral-environments~1]
def Laws.frame_const_let_next_sat_eq(tr, env, t, s, v, a, ht, ht1):
  ND.frame_const_let_next_sat_eq(tr, env, t, s, v, a, ht, ht1)

# [proof->req~behavioral-environments~1]
def Laws.frame_const_let_always_sat_eq(tr, env, t, s, v, a, h0, h1, h2, h3):
  ND.frame_const_let_always_sat_eq(tr, env, t, s, v, a, h0, h1, h2, h3)

# [proof->req~behavioral-integer-aggregates~1]
def Laws.let_occ_preserves_bag_sum(env, x, val, bag):
  ND.let_occ_preserves_bag_sum(env, x, val, bag)

# [proof->req~behavioral-integer-aggregates~1]
def Laws.let_occ_bag_drop_breaks_sum():
  {==}

# [proof->req~behavioral-environments~1]
def Laws.let_occ_shadow_clears_outer(env, x, outer_b, inner_val):
  ND.let_occ_shadow_clears_outer(env, x, outer_b, inner_val)

# [proof->req~behavioral-environments~1]
def Laws.let_occ_shadow_leak_breaks_sum():
  {==}

# [utest->req~behavioral-formula-denotation~1]
def Laws.observations():
  {==}

def main() -> List<&2, Nat>:
  Comparison.main()
