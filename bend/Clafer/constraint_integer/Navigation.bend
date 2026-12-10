import Base
import ./Binding.bend as Binding
import ./Fragment.bend as Fragment
import ../../FormalCD/integer/Integer.bend as Z
import ../../FormalCD/integer/Realization.bend as R
import ../../FormalCD/integer/Singleton.bend as Singleton
import ../../FormalCD/integer/Result.bend as Result
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/admitted/Span.bend as Ends
import ../../DPGraph/bagkeys/Fiber.bend as Fiber
import ../../DPGraph/family/Family.bend as Family
import ../../DPGraph/inclusion/Ambient.bend as Ambient
import ../../DPGraph/multiplicity/Meaning.bend as Meaning
import ../../DPGraph/navigation/Image.bend as Image
import ../../DPGraph/navigation/One.bend as One
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/span/Span.bend as Raw
import ../../DPGraph/support/Core.bend as Key

# SoSyM Appendix 6 (PDF p.34), D.3–D.4, §5.3 and §5.5:
# predicate-level integer extraction bridge, single-copy 1..1 navigation
# singleton laws, and Appendix 6 version/server navigation model.

def absurd(-A: Type, e: Empty) -> A:
  match e:

# ============================================================================
# 1. Predicate-level integer extraction bridge
# ============================================================================

# Pointwise extensional equivalence of ambient predicates.
# [impl->req~clafer-integer-extraction~1]
def SamePred(-U: Data, -P: U -> Type, -Q: U -> Type) -> Type:
  (@+x: U -> P(x) -> Q(x)) & (@+x: U -> Q(x) -> P(x))

def same_pred_refl(-U: Data, -P: U -> Type) -> SamePred(U, P, P):
  (x => p => p, x => p => p)

def same_pred_sym(-U: Data, -P: U -> Type, -Q: U -> Type,
    pq: SamePred(U, P, Q)) -> SamePred(U, Q, P):
  match pq:
    case (forth, back):
      (back, forth)

def same_pred_trans(-U: Data, -P: U -> Type, -Q: U -> Type, -S: U -> Type,
    pq: SamePred(U, P, Q), qs: SamePred(U, Q, S)) -> SamePred(U, P, S):
  match pq:
    case (fp, bp):
      match qs:
        case (fq, bq):
          (x => p => fq(x, fp(x, p)), x => s => bp(x, bq(x, s)))

def same_pred_eq_singleton(-U: Data, -a: U, -b: U, +eq: {a == b : U}) ->
    SamePred(U, x => {a == x : U}, x => {b == x : U}):
  (x => ax => Equal.trans(U, b, a, x, Equal.sym(U, a, b, eq), ax),
   x => bx => Equal.trans(U, a, b, x, eq, bx))

# The encoded singleton predicate for integer n under realization r.
# [impl->req~clafer-integer-extraction~1]
def EncodedPred(-U: Data, +r: R.Code<U>, +n: Z.Integer, x: U) -> Type:
  match r:
    case R.Code{Fn.Code{encode}, decode}:
      {encode(n) == x : U}

# Two independent equal-predicate observations for the same fixed integer,
# mirroring FormalCD/integer/Singleton.Extracts (SameExtent & SameExtent) so
# multi-element refutation and bidirectional vertex-result conversion stay
# provable in affine Bend.
# [impl->req~clafer-integer-extraction~1]
def PredExtracts(-U: Data, +r: R.Code<U>, -P: U -> Type, +n: Z.Integer) -> Type:
  SamePred(U, P, EncodedPred(U, r, n)) & SamePred(U, P, EncodedPred(U, r, n))

# [impl->req~clafer-integer-extraction~1]
def PredWellDefined(-U: Data, +r: R.Code<U>, -P: U -> Type) -> Type:
  &n: Z.Integer -> PredExtracts(U, r, P, n)

# [impl->req~clafer-integer-extraction~1]
def PredResult(-U: Data, +r: R.Code<U>, -P: U -> Type, res: Maybe<&2, Z.Integer>) -> Type:
  match res:
    case None{}:
      PredWellDefined(U, r, P) -> Empty
    case Some{n}:
      PredExtracts(U, r, P, n)

def pred_extracts_of_encoded(-U: Data, +r: R.Code<U>, +n: Z.Integer) ->
    PredExtracts(U, r, EncodedPred(U, r, n), n):
  (same_pred_refl(U, EncodedPred(U, r, n)), same_pred_refl(U, EncodedPred(U, r, n)))

# [proof->req~clafer-integer-extraction~1]
def pred_extracts_transport(-U: Data, +r: R.Code<U>, -P: U -> Type, -Q: U -> Type, +n: Z.Integer,
    pq1: SamePred(U, P, Q), pq2: SamePred(U, P, Q),
    ext: PredExtracts(U, r, P, n)) -> PredExtracts(U, r, Q, n):
  match ext:
    case (sp1, sp2):
      (same_pred_trans(U, Q, P, EncodedPred(U, r, n), same_pred_sym(U, P, Q, pq1), sp1),
       same_pred_trans(U, Q, P, EncodedPred(U, r, n), same_pred_sym(U, P, Q, pq2), sp2))

def pred_well_defined_transport(-U: Data, +r: R.Code<U>, -P: U -> Type, -Q: U -> Type,
    pq1: SamePred(U, P, Q), pq2: SamePred(U, P, Q),
    wd: PredWellDefined(U, r, P)) -> PredWellDefined(U, r, Q):
  match wd:
    case (+n, ext):
      (n, pred_extracts_transport(U, r, P, Q, n, pq1, pq2, ext))

# Vertex-level SameExtent -> predicate-level SamePred.
def same_pred_forth_step(-U: Data, -A: Data, -encode: Z.Integer -> U, -emb: A -> U,
    +n: Z.Integer, -x: U, -c: Vertex.Box<A>, eq_c: {emb(Vertex.unbox(A, c)) == x : U},
    lifted: &u: Vertex.Box<Unit> -> {emb(Vertex.unbox(A, c)) == encode(n) : U}) ->
    {encode(n) == x : U}:
  match lifted:
    case (u, eq_e):
      Equal.trans(U, encode(n), emb(Vertex.unbox(A, c)), x,
        Equal.sym(U, emb(Vertex.unbox(A, c)), encode(n), eq_e), eq_c)

def same_pred_forth_at(-U: Data, -A: Data, -encode: Z.Integer -> U, -emb: A -> U,
    +n: Z.Integer,
    forth: @+c: Vertex.Box<A> -> (&u: Vertex.Box<Unit> -> {emb(Vertex.unbox(A, c)) == encode(n) : U}),
    -x: U, hx: &c: Vertex.Box<A> -> {emb(Vertex.unbox(A, c)) == x : U}) ->
    {encode(n) == x : U}:
  match hx:
    case (+c, eq_c):
      same_pred_forth_step(U, A, encode, emb, n, x, c, eq_c, forth(c))

def same_pred_back_step(-U: Data, -A: Data, -encode: Z.Integer -> U, -emb: A -> U,
    +n: Z.Integer, -x: U, eq_x: {encode(n) == x : U},
    lifted: &c: Vertex.Box<A> -> {encode(n) == emb(Vertex.unbox(A, c)) : U}) ->
    &c: Vertex.Box<A> -> {emb(Vertex.unbox(A, c)) == x : U}:
  match lifted:
    case (+c, eq_c):
      (c, Equal.trans(U, emb(Vertex.unbox(A, c)), encode(n), x,
        Equal.sym(U, encode(n), emb(Vertex.unbox(A, c)), eq_c), eq_x))

def same_pred_of_same_extent(-U: Data, +r: R.Code<U>, +values: Vertex.Code<U>, +n: Z.Integer,
    se: Vertex.SameExtent(U, values, Singleton.encoded(U, r, n))) ->
    SamePred(U, x => Vertex.Contains(U, values, x), EncodedPred(U, r, n)):
  match r values:
    case R.Code{Fn.Code{encode}, decode} Vertex.Code{A, Fn.Code{emb}}:
      match se:
        case (forth, back):
          (x => hx => same_pred_forth_at(U, A, encode, emb, n, forth, x, hx),
           x => eq_x => same_pred_back_step(U, A, encode, emb, n, x, eq_x, back(Vertex.Box{Unit{}})))

def pred_extracts_of_singleton(-U: Data, +r: R.Code<U>, +values: Vertex.Code<U>, +n: Z.Integer,
    ext: Singleton.Extracts(U, r, values, n)) ->
    PredExtracts(U, r, x => Vertex.Contains(U, values, x), n):
  match ext:
    case (se1, se2):
      (same_pred_of_same_extent(U, r, values, n, se1),
       same_pred_of_same_extent(U, r, values, n, se2))

def pred_well_defined_of_singleton_at(-U: Data, +r: R.Code<U>, +values: Vertex.Code<U>,
    ex: &n: Z.Integer -> Singleton.Extracts(U, r, values, n)) ->
    PredWellDefined(U, r, x => Vertex.Contains(U, values, x)):
  match ex:
    case (+n, ext):
      (n, pred_extracts_of_singleton(U, r, values, n, ext))

def pred_well_defined_of_singleton(-U: Data, +r: R.Code<U>, +values: Vertex.Code<U>,
    swd: Singleton.WellDefined(U, r, values)) ->
    PredWellDefined(U, r, x => Vertex.Contains(U, values, x)):
  pred_well_defined_of_singleton_at(U, r, values, Singleton.extracts(U, r, values, swd))

# Predicate-level SamePred -> vertex-level SameExtent.
def same_extent_forth_step(-U: Data, -A: Data, -encode: Z.Integer -> U, -emb: A -> U,
    +n: Z.Integer, +c: Vertex.Box<A>,
    forth: @+x: U -> (&d: Vertex.Box<A> -> {emb(Vertex.unbox(A, d)) == x : U}) -> {encode(n) == x : U},
    realized: &x: U -> {x == emb(Vertex.unbox(A, c)) : U}) ->
    &u: Vertex.Box<Unit> -> {emb(Vertex.unbox(A, c)) == encode(n) : U}:
  match realized:
    case (+x, eq_x):
      +eq_x: {x == emb(Vertex.unbox(A, c)) : U} = eq_x
      (Vertex.Box{Unit{}},
       Equal.trans(U, emb(Vertex.unbox(A, c)), x, encode(n),
         Equal.sym(U, x, emb(Vertex.unbox(A, c)), eq_x),
         Equal.sym(U, encode(n), x, forth(x, (c, Equal.sym(U, x, emb(Vertex.unbox(A, c)), eq_x))))))

def same_extent_back_step(-U: Data, -A: Data, -encode: Z.Integer -> U, -emb: A -> U,
    +n: Z.Integer, -x: U, eq_x: {x == encode(n) : U},
    mem: &c: Vertex.Box<A> -> {emb(Vertex.unbox(A, c)) == x : U}) ->
    &c: Vertex.Box<A> -> {encode(n) == emb(Vertex.unbox(A, c)) : U}:
  match mem:
    case (+c, eq_c):
      (c, Equal.trans(U, encode(n), x, emb(Vertex.unbox(A, c)),
        Equal.sym(U, x, encode(n), eq_x),
        Equal.sym(U, emb(Vertex.unbox(A, c)), x, eq_c)))

def same_extent_of_same_pred_at(-U: Data, -A: Data, -encode: Z.Integer -> U, -decode: U -> Z.Integer,
    -emb: A -> U, +n: Z.Integer, +x: U, +eq_x: {x == encode(n) : U},
    val_live: @+c: Vertex.Box<A> -> (&y: U -> {y == emb(Vertex.unbox(A, c)) : U}),
    sp: SamePred(U, y => Vertex.Contains(U, Vertex.Code{A, Fn.Code{emb}}, y),
      EncodedPred(U, R.Code{Fn.Code{encode}, Fn.Code{decode}}, n))) ->
    Vertex.SameExtent(U, Vertex.Code{A, Fn.Code{emb}},
      Singleton.encoded(U, R.Code{Fn.Code{encode}, Fn.Code{decode}}, n)):
  match sp:
    case (forth, back):
      (c => same_extent_forth_step(U, A, encode, emb, n, c, forth, val_live(c)),
       u => same_extent_back_step(U, A, encode, emb, n, x, eq_x, back(x, Equal.sym(U, x, encode(n), eq_x))))

def pred_extracts_to_singleton_at(-U: Data, +r: R.Code<U>, +values: Vertex.Code<U>, +n: Z.Integer,
    val_live1: Fn.Realizes(Vertex.Carrier(U, values), U, Vertex.embedding(U, values)),
    val_live2: Fn.Realizes(Vertex.Carrier(U, values), U, Vertex.embedding(U, values)),
    ext: PredExtracts(U, r, x => Vertex.Contains(U, values, x), n),
    enc_at: Fn.RealizationAt(Z.Integer, U, R.encoding(U, r), n)) ->
    Singleton.Extracts(U, r, values, n):
  match r values:
    case R.Code{Fn.Code{encode}, Fn.Code{decode}} Vertex.Code{A, Fn.Code{emb}}:
      match ext:
        case (sp1, sp2):
          match enc_at:
            case (+x, eq_x):
              +eq_x: {x == encode(n) : U} = eq_x
              (same_extent_of_same_pred_at(U, A, encode, decode, emb, n, x, eq_x, val_live1, sp1),
               same_extent_of_same_pred_at(U, A, encode, decode, emb, n, x, eq_x, val_live2, sp2))

def pred_extracts_to_singleton(-U: Data, +r: R.Code<U>, +values: Vertex.Code<U>, +n: Z.Integer,
    enc_live: Fn.Realizes(Z.Integer, U, R.encoding(U, r)),
    val_live1: Fn.Realizes(Vertex.Carrier(U, values), U, Vertex.embedding(U, values)),
    val_live2: Fn.Realizes(Vertex.Carrier(U, values), U, Vertex.embedding(U, values)),
    ext: PredExtracts(U, r, x => Vertex.Contains(U, values, x), n)) ->
    Singleton.Extracts(U, r, values, n):
  pred_extracts_to_singleton_at(U, r, values, n, val_live1, val_live2, ext, enc_live(n))

def pred_well_defined_to_singleton_at(-U: Data, +r: R.Code<U>, +values: Vertex.Code<U>, +n: Z.Integer,
    val_live1: Fn.Realizes(Vertex.Carrier(U, values), U, Vertex.embedding(U, values)),
    val_live2: Fn.Realizes(Vertex.Carrier(U, values), U, Vertex.embedding(U, values)),
    ext: PredExtracts(U, r, x => Vertex.Contains(U, values, x), n),
    enc_at: Fn.RealizationAt(Z.Integer, U, R.encoding(U, r), n)) ->
    Singleton.WellDefined(U, r, values):
  match r values:
    case R.Code{Fn.Code{encode}, Fn.Code{decode}} Vertex.Code{A, Fn.Code{emb}}:
      match ext:
        case (sp1, sp2):
          match enc_at:
            case (+x, eq_x):
              +eq_x: {x == encode(n) : U} = eq_x
              (x,
               (Vertex.trans(U, Vertex.Code{A, Fn.Code{emb}},
                  Singleton.encoded(U, R.Code{Fn.Code{encode}, Fn.Code{decode}}, n),
                  Singleton.singleton(U, x),
                  same_extent_of_same_pred_at(U, A, encode, decode, emb, n, x, eq_x, val_live1, sp1),
                  Vertex.symm(U, Singleton.singleton(U, x),
                    Singleton.encoded(U, R.Code{Fn.Code{encode}, Fn.Code{decode}}, n),
                    Singleton.single_same(U, R.Code{Fn.Code{encode}, Fn.Code{decode}}, n, x, eq_x))),
                (Vertex.trans(U, Vertex.Code{A, Fn.Code{emb}},
                   Singleton.encoded(U, R.Code{Fn.Code{encode}, Fn.Code{decode}}, n),
                   Singleton.singleton(U, x),
                   same_extent_of_same_pred_at(U, A, encode, decode, emb, n, x, eq_x, val_live2, sp2),
                   Vertex.symm(U, Singleton.singleton(U, x),
                     Singleton.encoded(U, R.Code{Fn.Code{encode}, Fn.Code{decode}}, n),
                     Singleton.single_same(U, R.Code{Fn.Code{encode}, Fn.Code{decode}}, n, x, eq_x))),
                 (n, eq_x))))

def pred_well_defined_to_singleton(-U: Data, +r: R.Code<U>, +values: Vertex.Code<U>,
    enc_live: Fn.Realizes(Z.Integer, U, R.encoding(U, r)),
    val_live1: Fn.Realizes(Vertex.Carrier(U, values), U, Vertex.embedding(U, values)),
    val_live2: Fn.Realizes(Vertex.Carrier(U, values), U, Vertex.embedding(U, values)),
    pwd: PredWellDefined(U, r, x => Vertex.Contains(U, values, x))) ->
    Singleton.WellDefined(U, r, values):
  match pwd:
    case (+n, ext):
      pred_well_defined_to_singleton_at(U, r, values, n, val_live1, val_live2, ext, enc_live(n))

# Bidirectional bridge between FormalCD/integer Result.Valid and PredResult.
# [proof->req~clafer-integer-extraction~1]
def pred_result_of_vertex(-U: Data, +r: R.Code<U>, +values: Vertex.Code<U>,
    enc_live: Fn.Realizes(Z.Integer, U, R.encoding(U, r)),
    val_live1: Fn.Realizes(Vertex.Carrier(U, values), U, Vertex.embedding(U, values)),
    val_live2: Fn.Realizes(Vertex.Carrier(U, values), U, Vertex.embedding(U, values)),
    +res: Maybe<&2, Z.Integer>,
    valid: Result.Valid(U, r, values, res)) ->
    PredResult(U, r, x => Vertex.Contains(U, values, x), res):
  match res:
    case None{}:
      pwd => valid(pred_well_defined_to_singleton(U, r, values, enc_live, val_live1, val_live2, pwd))
    case Some{n}:
      pred_extracts_of_singleton(U, r, values, n, valid)

# [proof->req~clafer-integer-extraction~1]
def pred_result_to_vertex(-U: Data, +r: R.Code<U>, +values: Vertex.Code<U>,
    enc_live: Fn.Realizes(Z.Integer, U, R.encoding(U, r)),
    val_live1: Fn.Realizes(Vertex.Carrier(U, values), U, Vertex.embedding(U, values)),
    val_live2: Fn.Realizes(Vertex.Carrier(U, values), U, Vertex.embedding(U, values)),
    +res: Maybe<&2, Z.Integer>,
    valid: PredResult(U, r, x => Vertex.Contains(U, values, x), res)) ->
    Result.Valid(U, r, values, res):
  match res:
    case None{}:
      swd => valid(pred_well_defined_of_singleton(U, r, values, swd))
    case Some{n}:
      pred_extracts_to_singleton(U, r, values, n, enc_live, val_live1, val_live2, valid)

# Uniqueness of predicate-level extraction via encoding injectivity.
def pred_extracts_unique_step(-U: Data, -encode: Z.Integer -> U, -P: U -> Type,
    +m: Z.Integer, +n: Z.Integer,
    inj: Ambient.Injective(Z.Integer, U, Fn.Code{encode}),
    back1: @+x: U -> {encode(m) == x : U} -> P(x),
    forth2: @+x: U -> P(x) -> {encode(n) == x : U},
    at_m: &x: U -> {x == encode(m) : U}) -> {m == n : Z.Integer}:
  match at_m:
    case (+x, eq_m):
      +eq_m: {x == encode(m) : U} = eq_m
      inj(m, n, Equal.trans(U, encode(m), x, encode(n),
        Equal.sym(U, x, encode(m), eq_m),
        Equal.sym(U, encode(n), x, forth2(x, back1(x, Equal.sym(U, x, encode(m), eq_m))))))

def pred_extracts_unique_of_inj(-U: Data, +r: R.Code<U>, -P: U -> Type,
    +m: Z.Integer, +n: Z.Integer,
    live: Fn.Realizes(Z.Integer, U, R.encoding(U, r)),
    inj: Ambient.Injective(Z.Integer, U, R.encoding(U, r)),
    first: PredExtracts(U, r, P, m), second: PredExtracts(U, r, P, n)) ->
    {m == n : Z.Integer}:
  match r:
    case R.Code{Fn.Code{encode}, decode}:
      match first:
        case ((forth1, back1), sp1b):
          match second:
            case ((forth2, back2), sp2b):
              pred_extracts_unique_step(U, encode, P, m, n, inj, back1, forth2, live(m))

# [proof->req~clafer-integer-extraction~1]
def pred_extracts_unique_of_inverse(-U: Data, +r: R.Code<U>, -P: U -> Type,
    +m: Z.Integer, +n: Z.Integer,
    live: Fn.Realizes(Z.Integer, U, R.encoding(U, r)),
    inv1: R.Inverse(U, r), inv2: R.Inverse(U, r),
    first: PredExtracts(U, r, P, m), second: PredExtracts(U, r, P, n)) ->
    {m == n : Z.Integer}:
  pred_extracts_unique_of_inj(U, r, P, m, n, live, R.injective(U, r, inv1, inv2), first, second)

# [proof->req~clafer-integer-extraction~1]
def pred_extracts_unique(-U: Data, +r: R.Code<U>, -P: U -> Type,
    +m: Z.Integer, +n: Z.Integer,
    rv: R.Valid(U, r),
    first: PredExtracts(U, r, P, m), second: PredExtracts(U, r, P, n)) ->
    {m == n : Z.Integer}:
  match rv:
    case ((live, inj), rest):
      pred_extracts_unique_of_inj(U, r, P, m, n, live, inj, first, second)

# [proof->req~clafer-integer-extraction~1]
def pred_result_unique(-U: Data, +r: R.Code<U>, -P: U -> Type,
    rv: R.Valid(U, r),
    +first: Maybe<&2, Z.Integer>, +second: Maybe<&2, Z.Integer>,
    a: PredResult(U, r, P, first), b: PredResult(U, r, P, second)) ->
    {first == second : Maybe<&2, Z.Integer>}:
  match first second:
    case None{} None{}: {==}
    case None{} Some{n}: absurd({None{} == Some{n} : Maybe<&2, Z.Integer>}, a((n, b)))
    case Some{m} None{}: absurd({Some{m} == None{} : Maybe<&2, Z.Integer>}, b((m, a)))
    case Some{m} Some{n}:
      Equal.cong(Z.Integer, Maybe<&2, Z.Integer>, x => Some{x}, m, n,
        pred_extracts_unique(U, r, P, m, n, rv, a, b))

# Singleton-domain extraction bridge from Singleton.singleton / Binding.singleton_defined.
def singleton_contains_to_eq(-U: Data, +x: U, -y: U,
    hy: Vertex.Contains(U, Singleton.singleton(U, x), y)) -> {x == y : U}:
  match hy:
    case (u, eq): eq

def same_pred_singleton_contains(-U: Data, +x: U) ->
    SamePred(U, y => Vertex.Contains(U, Singleton.singleton(U, x), y), y => {x == y : U}):
  (y => hy => singleton_contains_to_eq(U, x, y, hy),
   y => eq => (Vertex.Box{Unit{}}, eq))

def pred_extracts_of_singleton_result(-U: Data, +r: R.Code<U>, +x: U, +n: Z.Integer,
    res: Result.Valid(U, r, Singleton.singleton(U, x), Some{n})) ->
    PredExtracts(U, r, y => {x == y : U}, n):
  pred_extracts_transport(U, r,
    y => Vertex.Contains(U, Singleton.singleton(U, x), y),
    y => {x == y : U},
    n,
    same_pred_singleton_contains(U, x),
    same_pred_singleton_contains(U, x),
    pred_extracts_of_singleton(U, r, Singleton.singleton(U, x), n, res))

def pred_extracts_of_singleton_defined_at(-U: Data, +r: R.Code<U>, +x: U, +n: Z.Integer,
    pair: Fn.At(U, Z.Integer, R.decoding(U, r), x, n) &
      Result.Valid(U, r, Singleton.singleton(U, x), Some{n})) ->
    &m: Z.Integer -> (Fn.At(U, Z.Integer, R.decoding(U, r), x, m) &
      PredExtracts(U, r, y => {x == y : U}, m)):
  match pair:
    case (dec_at, valid):
      (n, (dec_at, pred_extracts_of_singleton_result(U, r, x, n, valid)))

def pred_extracts_of_singleton_defined_step(-U: Data, +r: R.Code<U>, +x: U,
    res: &n: Z.Integer -> (Fn.At(U, Z.Integer, R.decoding(U, r), x, n) &
      Result.Valid(U, r, Singleton.singleton(U, x), Some{n}))) ->
    &n: Z.Integer -> (Fn.At(U, Z.Integer, R.decoding(U, r), x, n) &
      PredExtracts(U, r, y => {x == y : U}, n)):
  match res:
    case (n, pair):
      pred_extracts_of_singleton_defined_at(U, r, x, n, pair)

# [proof->req~clafer-integer-extraction~1]
def pred_extracts_of_singleton_domain(-U: Data, +r: R.Code<U>, +obj: Vertex.Code<U>,
    rv: R.Valid(U, r), dom: Vertex.SameExtent(U, obj, R.domain(U, r)),
    +x: U, hx: Vertex.Contains(U, obj, x)) ->
    &n: Z.Integer -> (Fn.At(U, Z.Integer, R.decoding(U, r), x, n) &
      PredExtracts(U, r, y => {x == y : U}, n)):
  pred_extracts_of_singleton_defined_step(U, r, x,
    Binding.domain_singleton_defined(U, r, rv, obj, dom, x, hx))

# Predicate-level failure modes: empty, multiple distinct values, off-domain.
def pred_none_of_empty_step(-U: Data, -encode: Z.Integer -> U, -P: U -> Type, +n: Z.Integer,
    empty: @+x: U -> P(x) -> Empty,
    back: @+x: U -> {encode(n) == x : U} -> P(x),
    at_n: &x: U -> {x == encode(n) : U}) -> Empty:
  match at_n:
    case (+x, eq):
      empty(x, back(x, Equal.sym(U, x, encode(n), eq)))

def pred_none_of_empty_in(-U: Data, +r: R.Code<U>, -P: U -> Type,
    live: Fn.Realizes(Z.Integer, U, R.encoding(U, r)),
    empty: @+x: U -> P(x) -> Empty,
    +n: Z.Integer, ext: PredExtracts(U, r, P, n)) -> Empty:
  match r:
    case R.Code{Fn.Code{encode}, decode}:
      match ext:
        case ((forth1, back1), sp2):
          pred_none_of_empty_step(U, encode, P, n, empty, back1, live(n))

def pred_none_of_empty_at(-U: Data, +r: R.Code<U>, -P: U -> Type,
    live: Fn.Realizes(Z.Integer, U, R.encoding(U, r)),
    empty: @+x: U -> P(x) -> Empty,
    pwd: PredWellDefined(U, r, P)) -> Empty:
  match pwd:
    case (n, ext):
      pred_none_of_empty_in(U, r, P, live, empty, n, ext)

# [proof->req~clafer-integer-extraction~1]
def pred_none_of_empty(-U: Data, +r: R.Code<U>, -P: U -> Type,
    live: Fn.Realizes(Z.Integer, U, R.encoding(U, r)),
    empty: @+x: U -> P(x) -> Empty) -> PredResult(U, r, P, None{}):
  pwd => pred_none_of_empty_at(U, r, P, live, empty, pwd)

def pred_none_of_multiple_in(-U: Data, +r: R.Code<U>, -P: U -> Type,
    +x: U, +y: U, px: P(x), py: P(y), neq: {x == y : U} -> Empty,
    +n: Z.Integer, ext: PredExtracts(U, r, P, n)) -> Empty:
  match r:
    case R.Code{Fn.Code{encode}, decode}:
      match ext:
        case ((forth1, back1), (forth2, back2)):
          neq(Equal.trans(U, x, encode(n), y,
            Equal.sym(U, encode(n), x, forth1(x, px)),
            forth2(y, py)))

def pred_none_of_multiple_at(-U: Data, +r: R.Code<U>, -P: U -> Type,
    +x: U, +y: U, px: P(x), py: P(y), neq: {x == y : U} -> Empty,
    pwd: PredWellDefined(U, r, P)) -> Empty:
  match pwd:
    case (n, ext):
      pred_none_of_multiple_in(U, r, P, x, y, px, py, neq, n, ext)

# [proof->req~clafer-integer-extraction~1]
def pred_none_of_multiple(-U: Data, +r: R.Code<U>, -P: U -> Type,
    +x: U, +y: U, px: P(x), py: P(y), neq: {x == y : U} -> Empty) ->
    PredResult(U, r, P, None{}):
  pwd => pred_none_of_multiple_at(U, r, P, x, y, px, py, neq, pwd)

def pred_none_of_wrong_domain_in(-U: Data, +r: R.Code<U>, -P: U -> Type,
    +x: U, px: P(x), absent: R.InDomain(U, r, x) -> Empty,
    +n: Z.Integer, ext: PredExtracts(U, r, P, n)) -> Empty:
  match r:
    case R.Code{Fn.Code{encode}, decode}:
      match ext:
        case ((forth1, back1), sp2):
          absent((n, Equal.sym(U, encode(n), x, forth1(x, px))))

def pred_none_of_wrong_domain_at(-U: Data, +r: R.Code<U>, -P: U -> Type,
    +x: U, px: P(x), absent: R.InDomain(U, r, x) -> Empty,
    pwd: PredWellDefined(U, r, P)) -> Empty:
  match pwd:
    case (n, ext):
      pred_none_of_wrong_domain_in(U, r, P, x, px, absent, n, ext)

# [proof->req~clafer-integer-extraction~1]
def pred_none_of_wrong_domain(-U: Data, +r: R.Code<U>, -P: U -> Type,
    +x: U, px: P(x), absent: R.InDomain(U, r, x) -> Empty) ->
    PredResult(U, r, P, None{}):
  pwd => pred_none_of_wrong_domain_at(U, r, P, x, px, absent, pwd)

# ============================================================================
# 2. Single-copy 1..1 navigation singleton and composition
# ============================================================================

def ArrowImage(-U: Data, +a: Arrow.Code<U>, -P: U -> Type, z: U) -> Type:
  Image.NavigationImage<U,
    Vertex.Carrier(U, Arrow.source(U, a)),
    Vertex.Carrier(U, Arrow.target(U, a)),
    Arrow.Head(U, a),
    Arrow.span(U, a),
    Vertex.embedding(U, Arrow.source(U, a)),
    Vertex.embedding(U, Arrow.target(U, a)),
    P, z>

def ArrowTraversal(-U: Data, +a: Arrow.Code<U>, -x: U, -y: U) -> Data:
  Image.Traversal<U,
    Vertex.Carrier(U, Arrow.source(U, a)),
    Vertex.Carrier(U, Arrow.target(U, a)),
    Arrow.Head(U, a),
    Arrow.span(U, a),
    Vertex.embedding(U, Arrow.source(U, a)),
    Vertex.embedding(U, Arrow.target(U, a)),
    x, y>

def ArrowTargetOne(-U: Data, +a: Arrow.Code<U>) -> Type:
  Meaning.TargetMultiplicity(
    Vertex.Carrier(U, Arrow.source(U, a)),
    Vertex.Carrier(U, Arrow.target(U, a)),
    Arrow.Head(U, a),
    Arrow.Identity(U, a),
    Arrow.span(U, a),
    Arrow.key(U, a),
    One.range())

def transport_contains(-U: Data, -v: Vertex.Code<U>, +w: Vertex.Code<U>, -u: U,
    same: {v == w : Vertex.Code<U>}, mem: Vertex.Contains(U, v, u)) -> Vertex.Contains(U, w, u):
  %same : Vertex.Contains(U, _, u)
  mem

def arrow_image_map(-U: Data, +a: Arrow.Code<U>, -P: U -> Type, -Q: U -> Type,
    f: @+x: U -> P(x) -> Q(x), +z: U, img: ArrowImage(U, a, P, z)) -> ArrowImage(U, a, Q, z):
  match img:
    case Image.NavigationImage{src, path, mem}:
      Image.NavigationImage{src, path, f(src, mem)}

# [proof->req~clafer-version-navigation~1]
def navigation_image_congr(-U: Data, +a: Arrow.Code<U>, -P: U -> Type, -Q: U -> Type,
    pq: SamePred(U, P, Q)) ->
    SamePred(U, z => ArrowImage(U, a, P, z), z => ArrowImage(U, a, Q, z)):
  match pq:
    case (forth, back):
      (z => img => arrow_image_map(U, a, P, Q, forth, z, img),
       z => img => arrow_image_map(U, a, Q, P, back, z, img))

def same_pred_singleton_to_image(-U: Data, +u: U) ->
    SamePred(U, x => {u == x : U}, Image.Singleton(U, u)):
  (x => eq => Equal.sym(U, u, x, eq),
   x => eq => Equal.sym(U, x, u, eq))

# Single-fiber uniqueness directly via One.characterize (1 copy of TargetMultiplicity).
def span_forward_targets(-U: Data, -B: Data, -H: Data, -t: H -> B, -bv: B -> U,
    -h: H, -k: H, -b0: B, -d: B, -y: U, -z: U,
    ht: {t(h) == b0 : B}, kt: {t(k) == d : B},
    to: {bv(b0) == y : U}, kto: {bv(d) == z : U},
    equal: {t(k) == t(h) : B}) -> {y == z : U}:
  Equal.trans(U, y, bv(b0), z, Equal.sym(U, bv(b0), y, to),
    Equal.trans(U, bv(b0), bv(d), z, Equal.cong(B, U, bv, b0, d,
      Equal.trans(B, b0, t(h), d, Equal.sym(B, t(h), b0, ht),
        Equal.trans(B, t(h), t(k), d, Equal.sym(B, t(k), t(h), equal), kt))), kto))

def span_forward_finish(-U: Data, -A: Data, -B: Data, -H: Data, -I: Data,
    -s: H -> A, -t: H -> B, +key: Fn.Code<H, I>, -av: A -> U, -bv: B -> U,
    +h: H, +k: H, +a0: A, -b0: B, +c: A, -d: B, -u: U, -y: U, -z: U, -v: U,
    +hs: {s(h) == a0 : A}, ht: {t(h) == b0 : B},
    from: {av(a0) == u : U}, to: {bv(b0) == y : U},
    ks: {s(k) == c : A}, kt: {t(k) == d : B},
    kfrom: {av(c) == v : U}, kto: {bv(d) == z : U}, member: {v == u : U},
    single: One.Single(Family.Fiber<A, B, H, Raw.Code{Fn.Code{s}, Fn.Code{t}}, a0>, I,
      Fiber.key(A, B, H, I, Raw.Code{Fn.Code{s}, Fn.Code{t}}, key, a0)),
    respect: Key.Respect(A, B, H, I, Raw.Code{Fn.Code{s}, Fn.Code{t}}, key),
    injective: Ambient.Injective(A, U, Fn.Code{av})) -> {y == z : U}:
  +c_eq_a0: {c == a0 : A} = injective(c, a0,
    Equal.trans(U, av(c), v, av(a0), kfrom,
      Equal.trans(U, v, u, av(a0), member, Equal.sym(U, av(a0), u, from))))
  +k_owned: {s(k) == a0 : A} = Equal.trans(A, s(k), c, a0, ks, c_eq_a0)
  span_forward_targets(U, B, H, t, bv, h, k, b0, d, y, z, ht, kt, to, kto,
    Key.target_ends(A, B, H, Raw.Code{Fn.Code{s}, Fn.Code{t}}, k, h,
      respect(k, h,
        Fiber.same_forward(A, B, H, I, Raw.Code{Fn.Code{s}, Fn.Code{t}}, key, a0,
          Family.Fiber{k, k_owned}, Family.Fiber{h, hs},
          single(Family.Fiber{k, k_owned}, Family.Fiber{h, hs})))))

# Clean single-copy path builder without duplicating injective.
def span_forward_known(-U: Data, -A: Data, -B: Data, -H: Data, -I: Data,
    +q: Raw.Code<A, B, H>, +key: Fn.Code<H, I>, +fa: Fn.Code<A, U>, +fb: Fn.Code<B, U>,
    +h: H, +a0: A, +b0: B, +u: U, +y: U,
    +hs: Ends.EqAt(H, A, A, Raw.source(A, B, H, q), Fn.identity(A), h, a0),
    +ht: Ends.EqAt(H, B, B, Raw.target(A, B, H, q), Fn.identity(B), h, b0),
    +from: Ambient.Equal(A, U, U, fa, Fn.identity(U), a0, u),
    +to: Ambient.Equal(B, U, U, fb, Fn.identity(U), b0, y),
    single: One.Single(Family.Fiber<A, B, H, q, a0>, I, Fiber.key(A, B, H, I, q, key, a0)),
    respect: Key.Respect(A, B, H, I, q, key),
    injective: Ambient.Injective(A, U, fa),
    -z: U, img: Image.NavigationImage<U, A, B, H, q, fa, fb, Image.Singleton(U, u), z>) ->
    {y == z : U}:
  match q fa fb:
    case Raw.Code{Fn.Code{s}, Fn.Code{t}} Fn.Code{av} Fn.Code{bv}:
      match img:
        case Image.NavigationImage{v, Image.Traversal{k, c, d, ks, kt, kfrom, kto}, member}:
          span_forward_finish(U, A, B, H, I, s, t, key, av, bv,
            h, k, a0, b0, c, d, u, y, z, v, hs, ht, from, to, ks, kt, kfrom, kto, member,
            single, respect, injective)

def span_same_pred_from_path(-U: Data, -A: Data, -B: Data, -H: Data, -I: Data,
    +q: Raw.Code<A, B, H>, +key: Fn.Code<H, I>, +fa: Fn.Code<A, U>, +fb: Fn.Code<B, U>,
    +u: U, +y: U,
    +path: Image.Traversal<U, A, B, H, q, fa, fb, u, y>,
    one: Meaning.TargetMultiplicity(A, B, H, I, q, key, One.range()),
    respect: Key.Respect(A, B, H, I, q, key),
    injective: Ambient.Injective(A, U, fa)) ->
    SamePred(U, z => Image.NavigationImage<U, A, B, H, q, fa, fb, Image.Singleton(U, u), z>, z => {y == z : U}):
  match path:
    case Image.Traversal{h, a0, b0, hs, ht, from, to}:
      (z => img => span_forward_known(U, A, B, H, I, q, key, fa, fb, h, a0, b0, u, y, hs, ht, from, to,
         One.to_single(Family.Fiber<A, B, H, q, a0>, I, Fiber.key(A, B, H, I, q, key, a0), one(a0)),
         respect, injective, z, img),
       z => eq => Image.singleton_backward(U, A, B, H, q, fa, fb, u, y, z,
         Image.Traversal{h, a0, b0, hs, ht, from, to}, Equal.sym(U, y, z, eq)))

type SpanSingleton<-U: Data, -A: Data, -B: Data, -H: Data,
    -q: Raw.Code<A, B, H>, -fa: Fn.Code<A, U>, -fb: Fn.Code<B, U>, -u: U> is Type:
  SpanSingleton{
    +target: U,
    +path: Image.Traversal<U, A, B, H, q, fa, fb, u, target>,
    member: &b: B -> Ambient.Equal(B, U, U, fb, Fn.identity(U), b, target),
    same: SamePred(U, z => Image.NavigationImage<U, A, B, H, q, fa, fb, Image.Singleton(U, u), z>, z => {target == z : U})
  }

def span_singleton_ambient(-U: Data, -A: Data, -B: Data, -H: Data, -I: Data,
    -s: H -> A, -t: H -> B, +key: Fn.Code<H, I>, +fa: Fn.Code<A, U>, -bv: B -> U,
    +a0: A, +h: H, +b0: B, +u: U,
    +owned: {s(h) == a0 : A}, +target_eq: {b0 == t(h) : B},
    +from: Ambient.Equal(A, U, U, fa, Fn.identity(U), a0, u),
    single: One.Single(Family.Fiber<A, B, H, Raw.Code{Fn.Code{s}, Fn.Code{t}}, a0>, I,
      Fiber.key(A, B, H, I, Raw.Code{Fn.Code{s}, Fn.Code{t}}, key, a0)),
    respect: Key.Respect(A, B, H, I, Raw.Code{Fn.Code{s}, Fn.Code{t}}, key),
    injective: Ambient.Injective(A, U, fa),
    res: &y: U -> {y == bv(b0) : U}) ->
    SpanSingleton<U, A, B, H, Raw.Code{Fn.Code{s}, Fn.Code{t}}, fa, Fn.Code{bv}, u>:
  match res:
    case (+y, to_rev):
      +ht: {t(h) == b0 : B} = Equal.sym(B, b0, t(h), target_eq)
      +to: {bv(b0) == y : U} = Equal.sym(U, y, bv(b0), to_rev)
      +path: Image.Traversal<U, A, B, H, Raw.Code{Fn.Code{s}, Fn.Code{t}}, fa, Fn.Code{bv}, u, y> =
        Image.Traversal{h, a0, b0, owned, ht, from, to}
      SpanSingleton{y, path, (b0, to),
        (z => img => span_forward_known(U, A, B, H, I, Raw.Code{Fn.Code{s}, Fn.Code{t}}, key, fa, Fn.Code{bv},
           h, a0, b0, u, y, owned, ht, from, to, single, respect, injective, z, img),
         z => eq => Image.singleton_backward(U, A, B, H, Raw.Code{Fn.Code{s}, Fn.Code{t}}, fa, Fn.Code{bv},
           u, y, z, path, Equal.sym(U, y, z, eq)))}

def span_singleton_target(-U: Data, -A: Data, -B: Data, -H: Data, -I: Data,
    -s: H -> A, -t: H -> B, +key: Fn.Code<H, I>, +fa: Fn.Code<A, U>, -bv: B -> U,
    +a0: A, +h: H, +u: U,
    +owned: {s(h) == a0 : A},
    +from: Ambient.Equal(A, U, U, fa, Fn.identity(U), a0, u),
    single: One.Single(Family.Fiber<A, B, H, Raw.Code{Fn.Code{s}, Fn.Code{t}}, a0>, I,
      Fiber.key(A, B, H, I, Raw.Code{Fn.Code{s}, Fn.Code{t}}, key, a0)),
    respect: Key.Respect(A, B, H, I, Raw.Code{Fn.Code{s}, Fn.Code{t}}, key),
    injective: Ambient.Injective(A, U, fa),
    tgt_emb_live: Fn.Realizes(B, U, Fn.Code{bv}),
    res: &b0: B -> {b0 == t(h) : B}) ->
    SpanSingleton<U, A, B, H, Raw.Code{Fn.Code{s}, Fn.Code{t}}, fa, Fn.Code{bv}, u>:
  match res:
    case (+b0, target_eq):
      span_singleton_ambient(U, A, B, H, I, s, t, key, fa, bv, a0, h, b0, u,
        owned, target_eq, from, single, respect, injective, tgt_emb_live(b0))

def span_singleton_characterized(-U: Data, -A: Data, -B: Data, -H: Data, -I: Data,
    +q: Raw.Code<A, B, H>, +key: Fn.Code<H, I>, +fa: Fn.Code<A, U>, +fb: Fn.Code<B, U>,
    +a0: A, +u: U,
    +from: Ambient.Equal(A, U, U, fa, Fn.identity(U), a0, u),
    raw_valid: Raw.Valid(A, B, H, q),
    tgt_emb_live: Fn.Realizes(B, U, fb),
    respect: Key.Respect(A, B, H, I, q, key),
    injective: Ambient.Injective(A, U, fa),
    char: Family.Fiber<A, B, H, q, a0> & One.Single(Family.Fiber<A, B, H, q, a0>, I, Fiber.key(A, B, H, I, q, key, a0))) ->
    SpanSingleton<U, A, B, H, q, fa, fb, u>:
  match q fb:
    case Raw.Code{Fn.Code{s}, Fn.Code{t}} Fn.Code{bv}:
      match raw_valid:
        case (src_live, tgt_live):
          match char:
            case (Family.Fiber{+h, owned}, single):
              span_singleton_target(U, A, B, H, I, s, t, key, fa, bv, a0, h, u,
                owned, from, single, respect, injective, tgt_emb_live, tgt_live(h))

def ArrowSingleton(-U: Data, +a: Arrow.Code<U>, -u: U) -> Type:
  SpanSingleton<U,
    Vertex.Carrier(U, Arrow.source(U, a)),
    Vertex.Carrier(U, Arrow.target(U, a)),
    Arrow.Head(U, a),
    Arrow.span(U, a),
    Vertex.embedding(U, Arrow.source(U, a)),
    Vertex.embedding(U, Arrow.target(U, a)),
    u>

def arrow_singleton_with_path(-U: Data, +a: Arrow.Code<U>,
    valid: Arrow.Valid(U, a), one: ArrowTargetOne(U, a),
    +u: U, hu: Vertex.Contains(U, Arrow.source(U, a), u)) ->
    ArrowSingleton(U, a, u):
  match valid:
    case (((src_emb_live, src_inj), (tgt_emb_live, tgt_inj)), (raw_valid, (key_live, respect))):
      match hu:
        case (+a0, from):
          span_singleton_characterized(U,
            Vertex.Carrier(U, Arrow.source(U, a)),
            Vertex.Carrier(U, Arrow.target(U, a)),
            Arrow.Head(U, a),
            Arrow.Identity(U, a),
            Arrow.span(U, a),
            Arrow.key(U, a),
            Vertex.embedding(U, Arrow.source(U, a)),
            Vertex.embedding(U, Arrow.target(U, a)),
            a0, u, from, raw_valid, tgt_emb_live, respect, src_inj,
            One.characterize(
              Family.Fiber<Vertex.Carrier(U, Arrow.source(U, a)), Vertex.Carrier(U, Arrow.target(U, a)), Arrow.Head(U, a), Arrow.span(U, a), a0>,
              Arrow.Identity(U, a),
              Fiber.key(Vertex.Carrier(U, Arrow.source(U, a)), Vertex.Carrier(U, Arrow.target(U, a)), Arrow.Head(U, a), Arrow.Identity(U, a), Arrow.span(U, a), Arrow.key(U, a), a0),
              one(a0)))

def drop_path(-U: Data, +a: Arrow.Code<U>, +u: U, res: ArrowSingleton(U, a, u)) ->
    &y: U -> (Vertex.Contains(U, Arrow.target(U, a), y) &
      SamePred(U, z => ArrowImage(U, a, Image.Singleton(U, u), z), z => {y == z : U})):
  match res:
    case SpanSingleton{y, path, hy, sp}:
      (y, (hy, sp))

# Single-copy 1..1 navigation singleton via One.characterize.
# [proof->req~clafer-version-navigation~1]
def navigation_singleton_of_one(-U: Data, +a: Arrow.Code<U>,
    valid: Arrow.Valid(U, a), one: ArrowTargetOne(U, a),
    +u: U, hu: Vertex.Contains(U, Arrow.source(U, a), u)) ->
    &y: U -> (Vertex.Contains(U, Arrow.target(U, a), y) &
      SamePred(U, z => ArrowImage(U, a, Image.Singleton(U, u), z), z => {y == z : U})):
  drop_path(U, a, u, arrow_singleton_with_path(U, a, valid, one, u, hu))

def arrow_same_pred_from_path(-U: Data, +a: Arrow.Code<U>,
    valid: Arrow.Valid(U, a), one: ArrowTargetOne(U, a),
    +u: U, +y: U, +path: ArrowTraversal(U, a, u, y)) ->
    SamePred(U, z => ArrowImage(U, a, Image.Singleton(U, u), z), z => {y == z : U}):
  match valid:
    case (((src_emb_live, src_inj), (tgt_emb_live, tgt_inj)), (raw_valid, (key_live, respect))):
      span_same_pred_from_path(U,
        Vertex.Carrier(U, Arrow.source(U, a)),
        Vertex.Carrier(U, Arrow.target(U, a)),
        Arrow.Head(U, a),
        Arrow.Identity(U, a),
        Arrow.span(U, a),
        Arrow.key(U, a),
        Vertex.embedding(U, Arrow.source(U, a)),
        Vertex.embedding(U, Arrow.target(U, a)),
        u, y, path, one, respect, src_inj)

def navigation_singleton_pair_step(-U: Data, +a: Arrow.Code<U>,
    valid2: Arrow.Valid(U, a), one2: ArrowTargetOne(U, a),
    +u: U, res: ArrowSingleton(U, a, u)) ->
    &y: U -> (Vertex.Contains(U, Arrow.target(U, a), y) &
      (SamePred(U, z => ArrowImage(U, a, Image.Singleton(U, u), z), z => {y == z : U}) &
       SamePred(U, z => ArrowImage(U, a, Image.Singleton(U, u), z), z => {y == z : U}))):
  match res:
    case SpanSingleton{y, path, hy, sp1}:
      (y, (hy, (sp1, arrow_same_pred_from_path(U, a, valid2, one2, u, y, path))))

def navigation_singleton_pair_of_one(-U: Data, +a: Arrow.Code<U>,
    valid1: Arrow.Valid(U, a), one1: ArrowTargetOne(U, a),
    valid2: Arrow.Valid(U, a), one2: ArrowTargetOne(U, a),
    +u: U, hu: Vertex.Contains(U, Arrow.source(U, a), u)) ->
    &y: U -> (Vertex.Contains(U, Arrow.target(U, a), y) &
      (SamePred(U, z => ArrowImage(U, a, Image.Singleton(U, u), z), z => {y == z : U}) &
       SamePred(U, z => ArrowImage(U, a, Image.Singleton(U, u), z), z => {y == z : U}))):
  navigation_singleton_pair_step(U, a, valid2, one2, u,
    arrow_singleton_with_path(U, a, valid1, one1, u, hu))

# 2-step composition of 1..1 navigation singletons.
def compose_step2_at(-U: Data, +a1: Arrow.Code<U>, +a2: Arrow.Code<U>, -P: U -> Type, +mid: U,
    sp_mid: SamePred(U, w => ArrowImage(U, a1, P, w), w => {mid == w : U}),
    +y: U,
    pair2: Vertex.Contains(U, Arrow.target(U, a2), y) &
      SamePred(U, z => ArrowImage(U, a2, Image.Singleton(U, mid), z), z => {y == z : U})) ->
    &t: U -> (Vertex.Contains(U, Arrow.target(U, a2), t) &
      SamePred(U, z => ArrowImage(U, a2, w => ArrowImage(U, a1, P, w), z), z => {t == z : U})):
  match pair2:
    case (hy, sp2):
      (y, (hy,
        same_pred_trans(U,
          z => ArrowImage(U, a2, w => ArrowImage(U, a1, P, w), z),
          z => ArrowImage(U, a2, Image.Singleton(U, mid), z),
          z => {y == z : U},
          navigation_image_congr(U, a2,
            w => ArrowImage(U, a1, P, w),
            Image.Singleton(U, mid),
            same_pred_trans(U,
              w => ArrowImage(U, a1, P, w),
              w => {mid == w : U},
              Image.Singleton(U, mid),
              sp_mid,
              same_pred_singleton_to_image(U, mid))),
          sp2)))

def compose_step2(-U: Data, +a1: Arrow.Code<U>, +a2: Arrow.Code<U>, -P: U -> Type, +mid: U,
    sp_mid: SamePred(U, w => ArrowImage(U, a1, P, w), w => {mid == w : U}),
    res2: &y: U -> (Vertex.Contains(U, Arrow.target(U, a2), y) &
      SamePred(U, z => ArrowImage(U, a2, Image.Singleton(U, mid), z), z => {y == z : U}))) ->
    &y: U -> (Vertex.Contains(U, Arrow.target(U, a2), y) &
      SamePred(U, z => ArrowImage(U, a2, w => ArrowImage(U, a1, P, w), z), z => {y == z : U})):
  match res2:
    case (y, pair2):
      compose_step2_at(U, a1, a2, P, mid, sp_mid, y, pair2)

def compose_step1_at(-U: Data, +a1: Arrow.Code<U>, +a2: Arrow.Code<U>,
    join_eq: {Arrow.target(U, a1) == Arrow.source(U, a2) : Vertex.Code<U>},
    -P: U -> Type, +u: U,
    pu: SamePred(U, P, x => {u == x : U}),
    v2: Arrow.Valid(U, a2), one2: ArrowTargetOne(U, a2),
    +mid: U,
    pair1: Vertex.Contains(U, Arrow.target(U, a1), mid) &
      SamePred(U, w => ArrowImage(U, a1, Image.Singleton(U, u), w), w => {mid == w : U})) ->
    &y: U -> (Vertex.Contains(U, Arrow.target(U, a2), y) &
      SamePred(U, z => ArrowImage(U, a2, w => ArrowImage(U, a1, P, w), z), z => {y == z : U})):
  match pair1:
    case (hmid, sp1):
      compose_step2(U, a1, a2, P, mid,
        same_pred_trans(U,
          w => ArrowImage(U, a1, P, w),
          w => ArrowImage(U, a1, Image.Singleton(U, u), w),
          w => {mid == w : U},
          navigation_image_congr(U, a1, P, Image.Singleton(U, u),
            same_pred_trans(U, P, x => {u == x : U}, Image.Singleton(U, u),
              pu, same_pred_singleton_to_image(U, u))),
          sp1),
        navigation_singleton_of_one(U, a2, v2, one2, mid,
          transport_contains(U, Arrow.target(U, a1), Arrow.source(U, a2), mid, join_eq, hmid)))

def compose_step1(-U: Data, +a1: Arrow.Code<U>, +a2: Arrow.Code<U>,
    join_eq: {Arrow.target(U, a1) == Arrow.source(U, a2) : Vertex.Code<U>},
    -P: U -> Type, +u: U,
    pu: SamePred(U, P, x => {u == x : U}),
    v2: Arrow.Valid(U, a2), one2: ArrowTargetOne(U, a2),
    res1: &mid: U -> (Vertex.Contains(U, Arrow.target(U, a1), mid) &
      SamePred(U, w => ArrowImage(U, a1, Image.Singleton(U, u), w), w => {mid == w : U}))) ->
    &y: U -> (Vertex.Contains(U, Arrow.target(U, a2), y) &
      SamePred(U, z => ArrowImage(U, a2, w => ArrowImage(U, a1, P, w), z), z => {y == z : U})):
  match res1:
    case (mid, pair1):
      compose_step1_at(U, a1, a2, join_eq, P, u, pu, v2, one2, mid, pair1)

# [proof->req~clafer-version-navigation~1]
def navigation_singleton_compose(-U: Data, +a1: Arrow.Code<U>, +a2: Arrow.Code<U>,
    join_eq: {Arrow.target(U, a1) == Arrow.source(U, a2) : Vertex.Code<U>},
    -P: U -> Type, +u: U,
    pu: SamePred(U, P, x => {u == x : U}),
    hu: Vertex.Contains(U, Arrow.source(U, a1), u),
    v1: Arrow.Valid(U, a1), one1: ArrowTargetOne(U, a1),
    v2: Arrow.Valid(U, a2), one2: ArrowTargetOne(U, a2)) ->
    &y: U -> (Vertex.Contains(U, Arrow.target(U, a2), y) &
      SamePred(U, z => ArrowImage(U, a2, w => ArrowImage(U, a1, P, w), z), z => {y == z : U})):
  compose_step1(U, a1, a2, join_eq, P, u, pu, v2, one2,
    navigation_singleton_of_one(U, a1, v1, one1, u, hu))

def compose_pair_step2_at(-U: Data, +a1: Arrow.Code<U>, +a2: Arrow.Code<U>, -P: U -> Type, +mid: U,
    sp_mid1: SamePred(U, w => ArrowImage(U, a1, P, w), w => {mid == w : U}),
    sp_mid2: SamePred(U, w => ArrowImage(U, a1, P, w), w => {mid == w : U}),
    +y: U,
    pair2: Vertex.Contains(U, Arrow.target(U, a2), y) &
      (SamePred(U, z => ArrowImage(U, a2, Image.Singleton(U, mid), z), z => {y == z : U}) &
       SamePred(U, z => ArrowImage(U, a2, Image.Singleton(U, mid), z), z => {y == z : U}))) ->
    &t: U -> (Vertex.Contains(U, Arrow.target(U, a2), t) &
      (SamePred(U, z => ArrowImage(U, a2, w => ArrowImage(U, a1, P, w), z), z => {t == z : U}) &
       SamePred(U, z => ArrowImage(U, a2, w => ArrowImage(U, a1, P, w), z), z => {t == z : U}))):
  match pair2:
    case (hy, (sp2a, sp2b)):
      (y, (hy,
        (same_pred_trans(U,
           z => ArrowImage(U, a2, w => ArrowImage(U, a1, P, w), z),
           z => ArrowImage(U, a2, Image.Singleton(U, mid), z),
           z => {y == z : U},
           navigation_image_congr(U, a2,
             w => ArrowImage(U, a1, P, w),
             Image.Singleton(U, mid),
             same_pred_trans(U,
               w => ArrowImage(U, a1, P, w),
               w => {mid == w : U},
               Image.Singleton(U, mid),
               sp_mid1,
               same_pred_singleton_to_image(U, mid))),
           sp2a),
         same_pred_trans(U,
           z => ArrowImage(U, a2, w => ArrowImage(U, a1, P, w), z),
           z => ArrowImage(U, a2, Image.Singleton(U, mid), z),
           z => {y == z : U},
           navigation_image_congr(U, a2,
             w => ArrowImage(U, a1, P, w),
             Image.Singleton(U, mid),
             same_pred_trans(U,
               w => ArrowImage(U, a1, P, w),
               w => {mid == w : U},
               Image.Singleton(U, mid),
               sp_mid2,
               same_pred_singleton_to_image(U, mid))),
           sp2b))))

def compose_pair_step2(-U: Data, +a1: Arrow.Code<U>, +a2: Arrow.Code<U>, -P: U -> Type, +mid: U,
    sp_mid1: SamePred(U, w => ArrowImage(U, a1, P, w), w => {mid == w : U}),
    sp_mid2: SamePred(U, w => ArrowImage(U, a1, P, w), w => {mid == w : U}),
    res2: &y: U -> (Vertex.Contains(U, Arrow.target(U, a2), y) &
      (SamePred(U, z => ArrowImage(U, a2, Image.Singleton(U, mid), z), z => {y == z : U}) &
       SamePred(U, z => ArrowImage(U, a2, Image.Singleton(U, mid), z), z => {y == z : U})))) ->
    &y: U -> (Vertex.Contains(U, Arrow.target(U, a2), y) &
      (SamePred(U, z => ArrowImage(U, a2, w => ArrowImage(U, a1, P, w), z), z => {y == z : U}) &
       SamePred(U, z => ArrowImage(U, a2, w => ArrowImage(U, a1, P, w), z), z => {y == z : U}))):
  match res2:
    case (y, pair2):
      compose_pair_step2_at(U, a1, a2, P, mid, sp_mid1, sp_mid2, y, pair2)

def compose_pair_step1_at(-U: Data, +a1: Arrow.Code<U>, +a2: Arrow.Code<U>,
    join_eq: {Arrow.target(U, a1) == Arrow.source(U, a2) : Vertex.Code<U>},
    -P: U -> Type, +u: U,
    pu1: SamePred(U, P, x => {u == x : U}),
    pu2: SamePred(U, P, x => {u == x : U}),
    v2a: Arrow.Valid(U, a2), one2a: ArrowTargetOne(U, a2),
    v2b: Arrow.Valid(U, a2), one2b: ArrowTargetOne(U, a2),
    +mid: U,
    pair1: Vertex.Contains(U, Arrow.target(U, a1), mid) &
      (SamePred(U, w => ArrowImage(U, a1, Image.Singleton(U, u), w), w => {mid == w : U}) &
       SamePred(U, w => ArrowImage(U, a1, Image.Singleton(U, u), w), w => {mid == w : U}))) ->
    &y: U -> (Vertex.Contains(U, Arrow.target(U, a2), y) &
      (SamePred(U, z => ArrowImage(U, a2, w => ArrowImage(U, a1, P, w), z), z => {y == z : U}) &
       SamePred(U, z => ArrowImage(U, a2, w => ArrowImage(U, a1, P, w), z), z => {y == z : U}))):
  match pair1:
    case (hmid, (sp1a, sp1b)):
      compose_pair_step2(U, a1, a2, P, mid,
        same_pred_trans(U,
          w => ArrowImage(U, a1, P, w),
          w => ArrowImage(U, a1, Image.Singleton(U, u), w),
          w => {mid == w : U},
          navigation_image_congr(U, a1, P, Image.Singleton(U, u),
            same_pred_trans(U, P, x => {u == x : U}, Image.Singleton(U, u),
              pu1, same_pred_singleton_to_image(U, u))),
          sp1a),
        same_pred_trans(U,
          w => ArrowImage(U, a1, P, w),
          w => ArrowImage(U, a1, Image.Singleton(U, u), w),
          w => {mid == w : U},
          navigation_image_congr(U, a1, P, Image.Singleton(U, u),
            same_pred_trans(U, P, x => {u == x : U}, Image.Singleton(U, u),
              pu2, same_pred_singleton_to_image(U, u))),
          sp1b),
        navigation_singleton_pair_of_one(U, a2, v2a, one2a, v2b, one2b, mid,
          transport_contains(U, Arrow.target(U, a1), Arrow.source(U, a2), mid, join_eq, hmid)))

def compose_pair_step1(-U: Data, +a1: Arrow.Code<U>, +a2: Arrow.Code<U>,
    join_eq: {Arrow.target(U, a1) == Arrow.source(U, a2) : Vertex.Code<U>},
    -P: U -> Type, +u: U,
    pu1: SamePred(U, P, x => {u == x : U}),
    pu2: SamePred(U, P, x => {u == x : U}),
    v2a: Arrow.Valid(U, a2), one2a: ArrowTargetOne(U, a2),
    v2b: Arrow.Valid(U, a2), one2b: ArrowTargetOne(U, a2),
    res1: &mid: U -> (Vertex.Contains(U, Arrow.target(U, a1), mid) &
      (SamePred(U, w => ArrowImage(U, a1, Image.Singleton(U, u), w), w => {mid == w : U}) &
       SamePred(U, w => ArrowImage(U, a1, Image.Singleton(U, u), w), w => {mid == w : U})))) ->
    &y: U -> (Vertex.Contains(U, Arrow.target(U, a2), y) &
      (SamePred(U, z => ArrowImage(U, a2, w => ArrowImage(U, a1, P, w), z), z => {y == z : U}) &
       SamePred(U, z => ArrowImage(U, a2, w => ArrowImage(U, a1, P, w), z), z => {y == z : U}))):
  match res1:
    case (mid, pair1):
      compose_pair_step1_at(U, a1, a2, join_eq, P, u, pu1, pu2, v2a, one2a, v2b, one2b, mid, pair1)

def navigation_singleton_compose_pair(-U: Data, +a1: Arrow.Code<U>, +a2: Arrow.Code<U>,
    join_eq: {Arrow.target(U, a1) == Arrow.source(U, a2) : Vertex.Code<U>},
    -P: U -> Type, +u: U,
    pu1: SamePred(U, P, x => {u == x : U}),
    pu2: SamePred(U, P, x => {u == x : U}),
    hu: Vertex.Contains(U, Arrow.source(U, a1), u),
    v1a: Arrow.Valid(U, a1), one1a: ArrowTargetOne(U, a1),
    v1b: Arrow.Valid(U, a1), one1b: ArrowTargetOne(U, a1),
    v2a: Arrow.Valid(U, a2), one2a: ArrowTargetOne(U, a2),
    v2b: Arrow.Valid(U, a2), one2b: ArrowTargetOne(U, a2)) ->
    &y: U -> (Vertex.Contains(U, Arrow.target(U, a2), y) &
      (SamePred(U, z => ArrowImage(U, a2, w => ArrowImage(U, a1, P, w), z), z => {y == z : U}) &
       SamePred(U, z => ArrowImage(U, a2, w => ArrowImage(U, a1, P, w), z), z => {y == z : U}))):
  compose_pair_step1(U, a1, a2, join_eq, P, u, pu1, pu2, v2a, one2a, v2b, one2b,
    navigation_singleton_pair_of_one(U, a1, v1a, one1a, v1b, one1b, u, hu))

# ============================================================================
# 3. Appendix 6 Model and version/server navigation theorems
# ============================================================================

# Selected 1..1 multiplicities plus integer binding on Fragment.support().
# No absent-server guard or numeric inequality is assumed.
# [impl->req~clafer-version-navigation~1]
type Model<-U: Data, +r: R.Code<U>, +m: Binding.ModelCode<Fragment.support(), U>> is Type:
  Model{
    binding: Binding.IntegerBinding<Fragment.support(), U, r, m>,
    version_head: ArrowTargetOne(U, Binding.arrow_at(Fragment.support(), U, m, Fragment.e_version_head())),
    version_dref: ArrowTargetOne(U, Binding.arrow_at(Fragment.support(), U, m, Fragment.e_version_dref())),
    server_head: ArrowTargetOne(U, Binding.arrow_at(Fragment.support(), U, m, Fragment.e_server_head())),
    server_dref: ArrowTargetOne(U, Binding.arrow_at(Fragment.support(), U, m, Fragment.e_server_dref()))
  }

# [impl->req~clafer-version-navigation~1]
def version_objects(-U: Data, +m: Binding.ModelCode<Fragment.support(), U>, -P: U -> Type, z: U) -> Type:
  ArrowImage(U, Binding.arrow_at(Fragment.support(), U, m, Fragment.e_version_dref()),
    w => ArrowImage(U, Binding.arrow_at(Fragment.support(), U, m, Fragment.e_version_head()), P, w), z)

# [impl->req~clafer-version-navigation~1]
def server_objects(-U: Data, +m: Binding.ModelCode<Fragment.support(), U>, -P: U -> Type, z: U) -> Type:
  ArrowImage(U, Binding.arrow_at(Fragment.support(), U, m, Fragment.e_server_dref()),
    w => ArrowImage(U, Binding.arrow_at(Fragment.support(), U, m, Fragment.e_server_head()), P, w), z)

# [impl->req~clafer-version-navigation~1]
def display_version_objects(-U: Data, +m: Binding.ModelCode<Fragment.support(), U>, +d: U, z: U) -> Type:
  version_objects(U, m, x => {d == x : U}, z)

# [impl->req~clafer-version-navigation~1]
def server_version_objects(-U: Data, +m: Binding.ModelCode<Fragment.support(), U>, +d: U, z: U) -> Type:
  version_objects(U, m, server_objects(U, m, x => {d == x : U}), z)

def version_join_eq(-U: Data, +m: Binding.ModelCode<Fragment.support(), U>) ->
    {Arrow.target(U, Binding.arrow_at(Fragment.support(), U, m, Fragment.e_version_head())) ==
     Arrow.source(U, Binding.arrow_at(Fragment.support(), U, m, Fragment.e_version_dref())) : Vertex.Code<U>}:
  Equal.trans(Vertex.Code<U>,
    Arrow.target(U, Binding.arrow_at(Fragment.support(), U, m, Fragment.e_version_head())),
    Binding.obj_at(Fragment.support(), U, m, Fragment.v_version()),
    Arrow.source(U, Binding.arrow_at(Fragment.support(), U, m, Fragment.e_version_dref())),
    Binding.arrow_target_eq(Fragment.support(), U, m, Fragment.e_version_head()),
    Equal.sym(Vertex.Code<U>,
      Arrow.source(U, Binding.arrow_at(Fragment.support(), U, m, Fragment.e_version_dref())),
      Binding.obj_at(Fragment.support(), U, m, Fragment.v_version()),
      Binding.arrow_source_eq(Fragment.support(), U, m, Fragment.e_version_dref())))

def server_join_eq(-U: Data, +m: Binding.ModelCode<Fragment.support(), U>) ->
    {Arrow.target(U, Binding.arrow_at(Fragment.support(), U, m, Fragment.e_server_head())) ==
     Arrow.source(U, Binding.arrow_at(Fragment.support(), U, m, Fragment.e_server_dref())) : Vertex.Code<U>}:
  Equal.trans(Vertex.Code<U>,
    Arrow.target(U, Binding.arrow_at(Fragment.support(), U, m, Fragment.e_server_head())),
    Binding.obj_at(Fragment.support(), U, m, Fragment.v_server()),
    Arrow.source(U, Binding.arrow_at(Fragment.support(), U, m, Fragment.e_server_dref())),
    Binding.arrow_target_eq(Fragment.support(), U, m, Fragment.e_server_head()),
    Equal.sym(Vertex.Code<U>,
      Arrow.source(U, Binding.arrow_at(Fragment.support(), U, m, Fragment.e_server_dref())),
      Binding.obj_at(Fragment.support(), U, m, Fragment.v_server()),
      Binding.arrow_source_eq(Fragment.support(), U, m, Fragment.e_server_dref())))

def transport_singleton_target_at(-U: Data, -v: Vertex.Code<U>, +w: Vertex.Code<U>, -Q: U -> Type,
    same: {v == w : Vertex.Code<U>}, +y: U,
    pair: Vertex.Contains(U, v, y) & SamePred(U, Q, z => {y == z : U})) ->
    &t: U -> (Vertex.Contains(U, w, t) & SamePred(U, Q, z => {t == z : U})):
  match pair:
    case (hy, sp):
      (y, (transport_contains(U, v, w, y, same, hy), sp))

def transport_singleton_target(-U: Data, -v: Vertex.Code<U>, +w: Vertex.Code<U>, -Q: U -> Type,
    same: {v == w : Vertex.Code<U>},
    res: &y: U -> (Vertex.Contains(U, v, y) & SamePred(U, Q, z => {y == z : U}))) ->
    &y: U -> (Vertex.Contains(U, w, y) & SamePred(U, Q, z => {y == z : U})):
  match res:
    case (y, pair):
      transport_singleton_target_at(U, v, w, Q, same, y, pair)

# [proof->req~clafer-version-navigation~1]
def version_singleton(-U: Data, +r: R.Code<U>, +m: Binding.ModelCode<Fragment.support(), U>,
    model: Model<U, r, m>, +x: U,
    hx: Vertex.Contains(U, Binding.obj_at(Fragment.support(), U, m, Fragment.v_comp()), x)) ->
    &y: U -> (Vertex.Contains(U, Binding.obj_at(Fragment.support(), U, m, Fragment.v_int()), y) &
      SamePred(U, z => version_objects(U, m, w => {x == w : U}, z), z => {y == z : U})):
  match model:
    case Model{Binding.IntegerBinding{rv, (vs, (av0, (av1, (av2, (av3, (av4, (av5, u_es))))))), sid, incs, doms}, vh, vd, sh, sd}:
      transport_singleton_target(U,
        Arrow.target(U, Binding.arrow_at(Fragment.support(), U, m, Fragment.e_version_dref())),
        Binding.obj_at(Fragment.support(), U, m, Fragment.v_int()),
        z => version_objects(U, m, w => {x == w : U}, z),
        Binding.arrow_target_eq(Fragment.support(), U, m, Fragment.e_version_dref()),
        navigation_singleton_compose(U,
          Binding.arrow_at(Fragment.support(), U, m, Fragment.e_version_head()),
          Binding.arrow_at(Fragment.support(), U, m, Fragment.e_version_dref()),
          version_join_eq(U, m),
          w => {x == w : U}, x,
          same_pred_refl(U, w => {x == w : U}),
          transport_contains(U,
            Binding.obj_at(Fragment.support(), U, m, Fragment.v_comp()),
            Arrow.source(U, Binding.arrow_at(Fragment.support(), U, m, Fragment.e_version_head())),
            x,
            Equal.sym(Vertex.Code<U>,
              Arrow.source(U, Binding.arrow_at(Fragment.support(), U, m, Fragment.e_version_head())),
              Binding.obj_at(Fragment.support(), U, m, Fragment.v_comp()),
              Binding.arrow_source_eq(Fragment.support(), U, m, Fragment.e_version_head())),
            hx),
          av2, vh, av3, vd))

# [proof->req~clafer-version-navigation~1]
def server_singleton(-U: Data, +r: R.Code<U>, +m: Binding.ModelCode<Fragment.support(), U>,
    model: Model<U, r, m>, +d: U,
    hd: Vertex.Contains(U, Binding.obj_at(Fragment.support(), U, m, Fragment.v_display()), d)) ->
    &e: U -> (Vertex.Contains(U, Binding.obj_at(Fragment.support(), U, m, Fragment.v_ecu()), e) &
      SamePred(U, z => server_objects(U, m, w => {d == w : U}, z), z => {e == z : U})):
  match model:
    case Model{Binding.IntegerBinding{rv, (vs, (av0, (av1, (av2, (av3, (av4, (av5, u_es))))))), sid, incs, doms}, vh, vd, sh, sd}:
      transport_singleton_target(U,
        Arrow.target(U, Binding.arrow_at(Fragment.support(), U, m, Fragment.e_server_dref())),
        Binding.obj_at(Fragment.support(), U, m, Fragment.v_ecu()),
        z => server_objects(U, m, w => {d == w : U}, z),
        Binding.arrow_target_eq(Fragment.support(), U, m, Fragment.e_server_dref()),
        navigation_singleton_compose(U,
          Binding.arrow_at(Fragment.support(), U, m, Fragment.e_server_head()),
          Binding.arrow_at(Fragment.support(), U, m, Fragment.e_server_dref()),
          server_join_eq(U, m),
          w => {d == w : U}, d,
          same_pred_refl(U, w => {d == w : U}),
          transport_contains(U,
            Binding.obj_at(Fragment.support(), U, m, Fragment.v_display()),
            Arrow.source(U, Binding.arrow_at(Fragment.support(), U, m, Fragment.e_server_head())),
            d,
            Equal.sym(Vertex.Code<U>,
              Arrow.source(U, Binding.arrow_at(Fragment.support(), U, m, Fragment.e_server_head())),
              Binding.obj_at(Fragment.support(), U, m, Fragment.v_display()),
              Binding.arrow_source_eq(Fragment.support(), U, m, Fragment.e_server_head())),
            hd),
          av4, sh, av5, sd))

# Convert a paired singleton target in obj(v_int) to PredWellDefined.
def pred_well_defined_of_in_domain(-U: Data, +r: R.Code<U>, -Q: U -> Type, +y: U,
    sp1: SamePred(U, Q, z => {y == z : U}),
    sp2: SamePred(U, Q, z => {y == z : U}),
    mem: R.InDomain(U, r, y)) -> PredWellDefined(U, r, Q):
  match r:
    case R.Code{Fn.Code{encode}, decode}:
      match mem:
        case (+n, at):
          +eq: {y == encode(n) : U} = at
          (n,
           (same_pred_trans(U, Q, z => {y == z : U}, x => {encode(n) == x : U},
              sp1, same_pred_eq_singleton(U, y, encode(n), eq)),
            same_pred_trans(U, Q, z => {y == z : U}, x => {encode(n) == x : U},
              sp2, same_pred_eq_singleton(U, y, encode(n), eq))))

def pred_well_defined_from_int_pair_at(-U: Data, +r: R.Code<U>,
    +m: Binding.ModelCode<Fragment.support(), U>, -Q: U -> Type,
    dom_int: Vertex.SameExtent(U, Binding.obj_at(Fragment.support(), U, m, Fragment.v_int()), R.domain(U, r)),
    +y: U,
    pair: Vertex.Contains(U, Arrow.target(U, Binding.arrow_at(Fragment.support(), U, m, Fragment.e_version_dref())), y) &
      (SamePred(U, Q, z => {y == z : U}) & SamePred(U, Q, z => {y == z : U}))) ->
    PredWellDefined(U, r, Q):
  match pair:
    case (hy, (sp1, sp2)):
      pred_well_defined_of_in_domain(U, r, Q, y, sp1, sp2,
        Binding.contains_in_domain(U, r,
          Binding.obj_at(Fragment.support(), U, m, Fragment.v_int()),
          dom_int, y,
          transport_contains(U,
            Arrow.target(U, Binding.arrow_at(Fragment.support(), U, m, Fragment.e_version_dref())),
            Binding.obj_at(Fragment.support(), U, m, Fragment.v_int()),
            y,
            Binding.arrow_target_eq(Fragment.support(), U, m, Fragment.e_version_dref()),
            hy)))

def pred_well_defined_from_int_pair(-U: Data, +r: R.Code<U>,
    +m: Binding.ModelCode<Fragment.support(), U>, -Q: U -> Type,
    dom_int: Vertex.SameExtent(U, Binding.obj_at(Fragment.support(), U, m, Fragment.v_int()), R.domain(U, r)),
    res: &y: U -> (Vertex.Contains(U, Arrow.target(U, Binding.arrow_at(Fragment.support(), U, m, Fragment.e_version_dref())), y) &
      (SamePred(U, Q, z => {y == z : U}) & SamePred(U, Q, z => {y == z : U})))) ->
    PredWellDefined(U, r, Q):
  match res:
    case (y, pair):
      pred_well_defined_from_int_pair_at(U, r, m, Q, dom_int, y, pair)

def display_version_defined(-U: Data, +r: R.Code<U>, +m: Binding.ModelCode<Fragment.support(), U>,
    m1: Model<U, r, m>, m2: Model<U, r, m>, +d: U,
    hd: Vertex.Contains(U, Binding.obj_at(Fragment.support(), U, m, Fragment.v_display()), d)) ->
    PredWellDefined(U, r, display_version_objects(U, m, d)):
  match m1 m2:
    case Model{Binding.IntegerBinding{rv1, (vs1, (av0_1, (av1_1, (av2_1, (av3_1, (av4_1, (av5_1, u1))))))), sid1, incs1, doms1}, vh1, vd1, sh1, sd1}
         Model{Binding.IntegerBinding{rv2, (vs2, (av0_2, (av1_2, (av2_2, (av3_2, (av4_2, (av5_2, u2))))))), sid2, incs2, doms2}, vh2, vd2, sh2, sd2}:
      pred_well_defined_from_int_pair(U, r, m,
        display_version_objects(U, m, d),
        Binding.integer_domain_at(Fragment.support(), U, r, m, doms1, Fragment.v_int(), {==}),
        navigation_singleton_compose_pair(U,
          Binding.arrow_at(Fragment.support(), U, m, Fragment.e_version_head()),
          Binding.arrow_at(Fragment.support(), U, m, Fragment.e_version_dref()),
          version_join_eq(U, m),
          x => {d == x : U}, d,
          same_pred_refl(U, x => {d == x : U}),
          same_pred_refl(U, x => {d == x : U}),
          transport_contains(U,
            Binding.obj_at(Fragment.support(), U, m, Fragment.v_comp()),
            Arrow.source(U, Binding.arrow_at(Fragment.support(), U, m, Fragment.e_version_head())),
            d,
            Equal.sym(Vertex.Code<U>,
              Arrow.source(U, Binding.arrow_at(Fragment.support(), U, m, Fragment.e_version_head())),
              Binding.obj_at(Fragment.support(), U, m, Fragment.v_comp()),
              Binding.arrow_source_eq(Fragment.support(), U, m, Fragment.e_version_head())),
            Vertex.contains_forward(U,
              Binding.obj_at(Fragment.support(), U, m, Fragment.v_display()),
              Binding.obj_at(Fragment.support(), U, m, Fragment.v_comp()),
              d,
              Binding.widen_subset(Fragment.support(), U, m, Fragment.v_display(), Fragment.v_comp(),
                Fragment.display_widen(), ((sid1, incs1), Unit{})),
              hd)),
          av2_1, vh1, av2_2, vh2, av3_1, vd1, av3_2, vd2))

def server_version_defined_at(-U: Data, +r: R.Code<U>, +m: Binding.ModelCode<Fragment.support(), U>,
    +d: U,
    av2_1: Arrow.Valid(U, Binding.arrow_at(Fragment.support(), U, m, Fragment.e_version_head())),
    vh1: ArrowTargetOne(U, Binding.arrow_at(Fragment.support(), U, m, Fragment.e_version_head())),
    av2_2: Arrow.Valid(U, Binding.arrow_at(Fragment.support(), U, m, Fragment.e_version_head())),
    vh2: ArrowTargetOne(U, Binding.arrow_at(Fragment.support(), U, m, Fragment.e_version_head())),
    av3_1: Arrow.Valid(U, Binding.arrow_at(Fragment.support(), U, m, Fragment.e_version_dref())),
    vd1: ArrowTargetOne(U, Binding.arrow_at(Fragment.support(), U, m, Fragment.e_version_dref())),
    av3_2: Arrow.Valid(U, Binding.arrow_at(Fragment.support(), U, m, Fragment.e_version_dref())),
    vd2: ArrowTargetOne(U, Binding.arrow_at(Fragment.support(), U, m, Fragment.e_version_dref())),
    sid1: Binding.SameId(Fragment.support(), U, m),
    incs1: Binding.Inclusions(Fragment.support(), U, m),
    dom_int: Vertex.SameExtent(U, Binding.obj_at(Fragment.support(), U, m, Fragment.v_int()), R.domain(U, r)),
    +e: U,
    pair: Vertex.Contains(U, Arrow.target(U, Binding.arrow_at(Fragment.support(), U, m, Fragment.e_server_dref())), e) &
      (SamePred(U, server_objects(U, m, x => {d == x : U}), z => {e == z : U}) &
       SamePred(U, server_objects(U, m, x => {d == x : U}), z => {e == z : U}))) ->
    PredWellDefined(U, r, server_version_objects(U, m, d)):
  match pair:
    case (he, (sp_s1, sp_s2)):
      pred_well_defined_from_int_pair(U, r, m,
        server_version_objects(U, m, d),
        dom_int,
        navigation_singleton_compose_pair(U,
          Binding.arrow_at(Fragment.support(), U, m, Fragment.e_version_head()),
          Binding.arrow_at(Fragment.support(), U, m, Fragment.e_version_dref()),
          version_join_eq(U, m),
          server_objects(U, m, x => {d == x : U}), e,
          sp_s1, sp_s2,
          transport_contains(U,
            Binding.obj_at(Fragment.support(), U, m, Fragment.v_comp()),
            Arrow.source(U, Binding.arrow_at(Fragment.support(), U, m, Fragment.e_version_head())),
            e,
            Equal.sym(Vertex.Code<U>,
              Arrow.source(U, Binding.arrow_at(Fragment.support(), U, m, Fragment.e_version_head())),
              Binding.obj_at(Fragment.support(), U, m, Fragment.v_comp()),
              Binding.arrow_source_eq(Fragment.support(), U, m, Fragment.e_version_head())),
            Vertex.contains_forward(U,
              Binding.obj_at(Fragment.support(), U, m, Fragment.v_ecu()),
              Binding.obj_at(Fragment.support(), U, m, Fragment.v_comp()),
              e,
              Binding.widen_subset(Fragment.support(), U, m, Fragment.v_ecu(), Fragment.v_comp(),
                Fragment.ecu_widen(), ((sid1, incs1), Unit{})),
              transport_contains(U,
                Arrow.target(U, Binding.arrow_at(Fragment.support(), U, m, Fragment.e_server_dref())),
                Binding.obj_at(Fragment.support(), U, m, Fragment.v_ecu()),
                e,
                Binding.arrow_target_eq(Fragment.support(), U, m, Fragment.e_server_dref()),
                he))),
          av2_1, vh1, av2_2, vh2, av3_1, vd1, av3_2, vd2))

def server_version_defined_step(-U: Data, +r: R.Code<U>, +m: Binding.ModelCode<Fragment.support(), U>,
    +d: U,
    av2_1: Arrow.Valid(U, Binding.arrow_at(Fragment.support(), U, m, Fragment.e_version_head())),
    vh1: ArrowTargetOne(U, Binding.arrow_at(Fragment.support(), U, m, Fragment.e_version_head())),
    av2_2: Arrow.Valid(U, Binding.arrow_at(Fragment.support(), U, m, Fragment.e_version_head())),
    vh2: ArrowTargetOne(U, Binding.arrow_at(Fragment.support(), U, m, Fragment.e_version_head())),
    av3_1: Arrow.Valid(U, Binding.arrow_at(Fragment.support(), U, m, Fragment.e_version_dref())),
    vd1: ArrowTargetOne(U, Binding.arrow_at(Fragment.support(), U, m, Fragment.e_version_dref())),
    av3_2: Arrow.Valid(U, Binding.arrow_at(Fragment.support(), U, m, Fragment.e_version_dref())),
    vd2: ArrowTargetOne(U, Binding.arrow_at(Fragment.support(), U, m, Fragment.e_version_dref())),
    sid1: Binding.SameId(Fragment.support(), U, m),
    incs1: Binding.Inclusions(Fragment.support(), U, m),
    dom_int: Vertex.SameExtent(U, Binding.obj_at(Fragment.support(), U, m, Fragment.v_int()), R.domain(U, r)),
    srv: &e: U -> (Vertex.Contains(U, Arrow.target(U, Binding.arrow_at(Fragment.support(), U, m, Fragment.e_server_dref())), e) &
      (SamePred(U, server_objects(U, m, x => {d == x : U}), z => {e == z : U}) &
       SamePred(U, server_objects(U, m, x => {d == x : U}), z => {e == z : U})))) ->
    PredWellDefined(U, r, server_version_objects(U, m, d)):
  match srv:
    case (e, pair):
      server_version_defined_at(U, r, m, d, av2_1, vh1, av2_2, vh2, av3_1, vd1, av3_2, vd2,
        sid1, incs1, dom_int, e, pair)

def server_version_defined(-U: Data, +r: R.Code<U>, +m: Binding.ModelCode<Fragment.support(), U>,
    m1: Model<U, r, m>, m2: Model<U, r, m>, +d: U,
    hd: Vertex.Contains(U, Binding.obj_at(Fragment.support(), U, m, Fragment.v_display()), d)) ->
    PredWellDefined(U, r, server_version_objects(U, m, d)):
  match m1 m2:
    case Model{Binding.IntegerBinding{rv1, (vs1, (av0_1, (av1_1, (av2_1, (av3_1, (av4_1, (av5_1, u1))))))), sid1, incs1, doms1}, vh1, vd1, sh1, sd1}
         Model{Binding.IntegerBinding{rv2, (vs2, (av0_2, (av1_2, (av2_2, (av3_2, (av4_2, (av5_2, u2))))))), sid2, incs2, doms2}, vh2, vd2, sh2, sd2}:
      server_version_defined_step(U, r, m, d,
        av2_1, vh1, av2_2, vh2, av3_1, vd1, av3_2, vd2,
        sid1, incs1,
        Binding.integer_domain_at(Fragment.support(), U, r, m, doms1, Fragment.v_int(), {==}),
        navigation_singleton_compose_pair(U,
          Binding.arrow_at(Fragment.support(), U, m, Fragment.e_server_head()),
          Binding.arrow_at(Fragment.support(), U, m, Fragment.e_server_dref()),
          server_join_eq(U, m),
          x => {d == x : U}, d,
          same_pred_refl(U, x => {d == x : U}),
          same_pred_refl(U, x => {d == x : U}),
          transport_contains(U,
            Binding.obj_at(Fragment.support(), U, m, Fragment.v_display()),
            Arrow.source(U, Binding.arrow_at(Fragment.support(), U, m, Fragment.e_server_head())),
            d,
            Equal.sym(Vertex.Code<U>,
              Arrow.source(U, Binding.arrow_at(Fragment.support(), U, m, Fragment.e_server_head())),
              Binding.obj_at(Fragment.support(), U, m, Fragment.v_display()),
              Binding.arrow_source_eq(Fragment.support(), U, m, Fragment.e_server_head())),
            hd),
          av4_1, sh1, av4_2, sh2, av5_1, sd1, av5_2, sd2))

def operands_defined_at(-U: Data, +r: R.Code<U>, +m: Binding.ModelCode<Fragment.support(), U>,
    m_display1: Model<U, r, m>, m_display2: Model<U, r, m>,
    m_server1: Model<U, r, m>, m_server2: Model<U, r, m>,
    +d: U,
    +a_disp: Vertex.Carrier(U, Binding.obj_at(Fragment.support(), U, m, Fragment.v_display())),
    +eq_disp: Ambient.Equal(
      Vertex.Carrier(U, Binding.obj_at(Fragment.support(), U, m, Fragment.v_display())),
      U, U,
      Vertex.embedding(U, Binding.obj_at(Fragment.support(), U, m, Fragment.v_display())),
      Fn.identity(U), a_disp, d)) ->
    (PredWellDefined(U, r, display_version_objects(U, m, d)) &
     PredWellDefined(U, r, server_version_objects(U, m, d))):
  (display_version_defined(U, r, m, m_display1, m_display2, d, (a_disp, eq_disp)),
   server_version_defined(U, r, m, m_server1, m_server2, d, (a_disp, eq_disp)))

# Well-definedness of both Appendix 6 comparison operands on the same fixed
# realization and model (two independent Model copies per operand match the
# two-observation PredExtracts / Singleton.Extracts protocol).
# [proof->req~clafer-version-navigation~1]
def operands_defined(-U: Data, +r: R.Code<U>, +m: Binding.ModelCode<Fragment.support(), U>,
    m_display1: Model<U, r, m>, m_display2: Model<U, r, m>,
    m_server1: Model<U, r, m>, m_server2: Model<U, r, m>,
    +d: U,
    hd: Vertex.Contains(U, Binding.obj_at(Fragment.support(), U, m, Fragment.v_display()), d)) ->
    (PredWellDefined(U, r, display_version_objects(U, m, d)) &
     PredWellDefined(U, r, server_version_objects(U, m, d))):
  match hd:
    case (+a_disp, eq_disp):
      operands_defined_at(U, r, m, m_display1, m_display2, m_server1, m_server2, d, a_disp, eq_disp)
