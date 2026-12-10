import Base
import ../constraint_typing/Expr.bend as Expr
import ../constraint_integer/Navigation.bend as Navigation
import ../syntax/Natural.bend as Natural
import ../../FormalCD/integer/Integer.bend as Z
import ../../FormalCD/integer/OrderNat.bend as OrderNat
import ../../FormalCD/integer/Realization.bend as R
import ../../DPGraph/admitted/Pair.bend as Pair
import ../../DPGraph/admitted/Span.bend as Ends
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/isomorphism/Iso.bend as Iso
import ../../DPGraph/multiplicity/Batch.bend as Batch
import ../../DPGraph/multiplicity/Embedding.bend as Embedding
import ../../DPGraph/multiplicity/Finite.bend as Finite
import ../../DPGraph/navigation/FiniteEmbedding.bend as FiniteEmbedding
import ../../DPGraph/navigation/FiniteOrder.bend as Order
import ../../DPGraph/navigation/Image.bend as Image
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/signature/Index.bend as Index

# SoSyM Appendix 4 D.1-D.4 / Figure 28, with Q3 ordinary intersection:
# extensional unary and binary collections, relational image and join,
# constructive finite cardinality with uniqueness, finite subset filtering,
# Cartesian product cardinality, and non-finiteness of integer extents.

# ============================================================================
# 1. Extensional unary and binary collections (ObjSet, RelSet)
# ============================================================================

def ObjPair(-U: Data) -> Data:
  Pair.LinkPair<U, U>

def obj_pair(-U: Data, x: U, y: U) -> ObjPair(U):
  Pair.LinkPair{x, y}

def obj_fst(-U: Data, p: ObjPair(U)) -> U:
  Pair.left(U, U, p)

def obj_snd(-U: Data, p: ObjPair(U)) -> U:
  Pair.right(U, U, p)

def obj_pair_ext(-U: Data, -x1: U, -x2: U, -y1: U, -y2: U,
    hx: {x1 == x2 : U}, hy: {y1 == y2 : U}) ->
    {Pair.LinkPair{x1, y1} == Pair.LinkPair{x2, y2} : ObjPair(U)}:
  Pair.ext(U, U, x1, x2, y1, y2, hx, hy)

def SameObjSet(-U: Data, -P: U -> Type, -Q: U -> Type) -> Type:
  (@+x: U -> P(x) -> Q(x)) & (@+x: U -> Q(x) -> P(x))

def same_obj_refl(-U: Data, -P: U -> Type) -> SameObjSet(U, P, P):
  (x => p => p, x => p => p)

def same_obj_sym(-U: Data, -P: U -> Type, -Q: U -> Type,
    pq: SameObjSet(U, P, Q)) -> SameObjSet(U, Q, P):
  match pq:
    case (forth, back): (back, forth)

def same_obj_trans(-U: Data, -P: U -> Type, -Q: U -> Type, -S: U -> Type,
    pq: SameObjSet(U, P, Q), qs: SameObjSet(U, Q, S)) -> SameObjSet(U, P, S):
  match pq:
    case (fp, bp):
      match qs:
        case (fq, bq):
          (x => p => fq(x, fp(x, p)), x => s => bp(x, bq(x, s)))

def SameRelSet(-U: Data, -P: U -> U -> Type, -Q: U -> U -> Type) -> Type:
  (@+x: U -> @+y: U -> P(x, y) -> Q(x, y)) & (@+x: U -> @+y: U -> Q(x, y) -> P(x, y))

def same_rel_refl(-U: Data, -P: U -> U -> Type) -> SameRelSet(U, P, P):
  (x => y => p => p, x => y => p => p)

def same_rel_sym(-U: Data, -P: U -> U -> Type, -Q: U -> U -> Type,
    pq: SameRelSet(U, P, Q)) -> SameRelSet(U, Q, P):
  match pq:
    case (forth, back): (back, forth)

def same_rel_trans(-U: Data, -P: U -> U -> Type, -Q: U -> U -> Type, -S: U -> U -> Type,
    pq: SameRelSet(U, P, Q), qs: SameRelSet(U, Q, S)) -> SameRelSet(U, P, S):
  match pq:
    case (fp, bp):
      match qs:
        case (fq, bq):
          (x => y => p => fq(x, y, fp(x, y, p)),
           x => y => s => bp(x, y, bq(x, y, s)))

def SubsetObj(-U: Data, -P: U -> Type, -Q: U -> Type) -> Type:
  @+x: U -> P(x) -> Q(x)

def subset_obj_refl(-U: Data, -P: U -> Type) -> SubsetObj(U, P, P):
  x => p => p

def subset_obj_trans(-U: Data, -P: U -> Type, -Q: U -> Type, -S: U -> Type,
    pq: SubsetObj(U, P, Q), qs: SubsetObj(U, Q, S)) -> SubsetObj(U, P, S):
  x => p => qs(x, pq(x, p))

def subset_obj_antisymm(-U: Data, -P: U -> Type, -Q: U -> Type,
    pq: SubsetObj(U, P, Q), qp: SubsetObj(U, Q, P)) -> SameObjSet(U, P, Q):
  (pq, qp)

def same_obj_to_subset_left(-U: Data, -P: U -> Type, -Q: U -> Type,
    pq: SameObjSet(U, P, Q)) -> SubsetObj(U, P, Q):
  match pq:
    case (forth, back): forth

def same_obj_to_subset_right(-U: Data, -P: U -> Type, -Q: U -> Type,
    pq: SameObjSet(U, P, Q)) -> SubsetObj(U, Q, P):
  match pq:
    case (forth, back): back

def SubsetRel(-U: Data, -P: U -> U -> Type, -Q: U -> U -> Type) -> Type:
  @+x: U -> @+y: U -> P(x, y) -> Q(x, y)

def subset_rel_refl(-U: Data, -P: U -> U -> Type) -> SubsetRel(U, P, P):
  x => y => p => p

def subset_rel_trans(-U: Data, -P: U -> U -> Type, -Q: U -> U -> Type, -S: U -> U -> Type,
    pq: SubsetRel(U, P, Q), qs: SubsetRel(U, Q, S)) -> SubsetRel(U, P, S):
  x => y => p => qs(x, y, pq(x, y, p))

def subset_rel_antisymm(-U: Data, -P: U -> U -> Type, -Q: U -> U -> Type,
    pq: SubsetRel(U, P, Q), qp: SubsetRel(U, Q, P)) -> SameRelSet(U, P, Q):
  (pq, qp)

def same_rel_to_subset_left(-U: Data, -P: U -> U -> Type, -Q: U -> U -> Type,
    pq: SameRelSet(U, P, Q)) -> SubsetRel(U, P, Q):
  match pq:
    case (forth, back): forth

def same_rel_to_subset_right(-U: Data, -P: U -> U -> Type, -Q: U -> U -> Type,
    pq: SameRelSet(U, P, Q)) -> SubsetRel(U, Q, P):
  match pq:
    case (forth, back): back

def EmptyObj(-U: Data, x: U) -> Type:
  Empty

def EmptyRel(-U: Data, x: U, y: U) -> Type:
  Empty

def SingletonObj(-U: Data, -a: U, x: U) -> Type:
  {a == x : U}

def same_obj_singleton_eq(-U: Data, -a: U, -b: U, +eq: {a == b : U}) ->
    SameObjSet(U, SingletonObj(U, a), SingletonObj(U, b)):
  (x => ax => Equal.trans(U, b, a, x, Equal.sym(U, a, b, eq), ax),
   x => bx => Equal.trans(U, a, b, x, eq, bx))

# Q3 set operations: union, difference, and ordinary intersection.
# [impl->req~clafer-constraint-denotation~1]
def OpObj(-U: Data, op: Expr.SetOp, -P: U -> Type, -Q: U -> Type, x: U) -> Type:
  match op:
    case Expr.UnionOp{}: Either<&1, &1, P(x), Q(x)>
    case Expr.DifferenceOp{}: P(x) & (Q(x) -> Empty)
    case Expr.IntersectionOp{}: P(x) & Q(x)

# [impl->req~clafer-constraint-denotation~1]
def OpRel(-U: Data, op: Expr.SetOp, -P: U -> U -> Type, -Q: U -> U -> Type, x: U, y: U) -> Type:
  match op:
    case Expr.UnionOp{}: Either<&1, &1, P(x, y), Q(x, y)>
    case Expr.DifferenceOp{}: P(x, y) & (Q(x, y) -> Empty)
    case Expr.IntersectionOp{}: P(x, y) & Q(x, y)

def either_map(-A1: Type, -A2: Type, -B1: Type, -B2: Type,
    fa: A1 -> A2, fb: B1 -> B2, e: Either<&1, &1, A1, B1>) -> Either<&1, &1, A2, B2>:
  match e:
    case Inl{a}: Inl{fa(a)}
    case Inr{b}: Inr{fb(b)}

def diff_map(-A1: Type, -A2: Type, -B1: Type, -B2: Type,
    fa: A1 -> A2, fb_back: B2 -> B1, d: A1 & (B1 -> Empty)) -> A2 & (B2 -> Empty):
  match d:
    case (a, nb): (fa(a), b2 => nb(fb_back(b2)))

def inter_map(-A1: Type, -A2: Type, -B1: Type, -B2: Type,
    fa: A1 -> A2, fb: B1 -> B2, p: A1 & B1) -> A2 & B2:
  match p:
    case (a, b): (fa(a), fb(b))

def op_obj_congr(-U: Data, op: Expr.SetOp,
    -P1: U -> Type, -P2: U -> Type, -Q1: U -> Type, -Q2: U -> Type,
    hp: SameObjSet(U, P1, P2), hq: SameObjSet(U, Q1, Q2)) ->
    SameObjSet(U, OpObj(U, op, P1, Q1), OpObj(U, op, P2, Q2)):
  match op:
    case Expr.UnionOp{}:
      match hp:
        case (fp, bp):
          match hq:
            case (fq, bq):
              (x => e => either_map(P1(x), P2(x), Q1(x), Q2(x), fp(x), fq(x), e),
               x => e => either_map(P2(x), P1(x), Q2(x), Q1(x), bp(x), bq(x), e))
    case Expr.DifferenceOp{}:
      match hp:
        case (fp, bp):
          match hq:
            case (fq, bq):
              (x => d => diff_map(P1(x), P2(x), Q1(x), Q2(x), fp(x), bq(x), d),
               x => d => diff_map(P2(x), P1(x), Q2(x), Q1(x), bp(x), fq(x), d))
    case Expr.IntersectionOp{}:
      match hp:
        case (fp, bp):
          match hq:
            case (fq, bq):
              (x => p => inter_map(P1(x), P2(x), Q1(x), Q2(x), fp(x), fq(x), p),
               x => p => inter_map(P2(x), P1(x), Q2(x), Q1(x), bp(x), bq(x), p))

def op_rel_congr(-U: Data, op: Expr.SetOp,
    -P1: U -> U -> Type, -P2: U -> U -> Type, -Q1: U -> U -> Type, -Q2: U -> U -> Type,
    hp: SameRelSet(U, P1, P2), hq: SameRelSet(U, Q1, Q2)) ->
    SameRelSet(U, OpRel(U, op, P1, Q1), OpRel(U, op, P2, Q2)):
  match op:
    case Expr.UnionOp{}:
      match hp:
        case (fp, bp):
          match hq:
            case (fq, bq):
              (x => y => e => either_map(P1(x, y), P2(x, y), Q1(x, y), Q2(x, y), fp(x, y), fq(x, y), e),
               x => y => e => either_map(P2(x, y), P1(x, y), Q2(x, y), Q1(x, y), bp(x, y), bq(x, y), e))
    case Expr.DifferenceOp{}:
      match hp:
        case (fp, bp):
          match hq:
            case (fq, bq):
              (x => y => d => diff_map(P1(x, y), P2(x, y), Q1(x, y), Q2(x, y), fp(x, y), bq(x, y), d),
               x => y => d => diff_map(P2(x, y), P1(x, y), Q2(x, y), Q1(x, y), bp(x, y), fq(x, y), d))
    case Expr.IntersectionOp{}:
      match hp:
        case (fp, bp):
          match hq:
            case (fq, bq):
              (x => y => p => inter_map(P1(x, y), P2(x, y), Q1(x, y), Q2(x, y), fp(x, y), fq(x, y), p),
               x => y => p => inter_map(P2(x, y), P1(x, y), Q2(x, y), Q1(x, y), bp(x, y), bq(x, y), p))

# Empty-collection algebraic laws for OpObj and OpRel.
def either_elim_left(-A: Type, e: Either<&1, &1, Empty, A>) -> A:
  match e:
    case Inl{bad}: Index.absurd(A, bad)
    case Inr{a}: a

def either_elim_right(-A: Type, e: Either<&1, &1, A, Empty>) -> A:
  match e:
    case Inl{a}: a
    case Inr{bad}: Index.absurd(A, bad)

def fst_t(-A: Type, -B: Type, p: A & B) -> A:
  match p:
    case (a, b): a

def snd_t(-A: Type, -B: Type, p: A & B) -> B:
  match p:
    case (a, b): b

# [proof->req~clafer-constraint-denotation~1]
def op_obj_union_empty_left(-U: Data, -P: U -> Type) ->
    SameObjSet(U, OpObj(U, Expr.UnionOp{}, EmptyObj(U), P), P):
  (x => e => either_elim_left(P(x), e), x => p => Inr{p})

# [proof->req~clafer-constraint-denotation~1]
def op_obj_union_empty_right(-U: Data, -P: U -> Type) ->
    SameObjSet(U, OpObj(U, Expr.UnionOp{}, P, EmptyObj(U)), P):
  (x => e => either_elim_right(P(x), e), x => p => Inl{p})

# [proof->req~clafer-constraint-denotation~1]
def op_obj_diff_empty_left(-U: Data, -P: U -> Type) ->
    SameObjSet(U, OpObj(U, Expr.DifferenceOp{}, EmptyObj(U), P), EmptyObj(U)):
  (x => d => fst_t(Empty, P(x) -> Empty, d),
   x => bad => Index.absurd(OpObj(U, Expr.DifferenceOp{}, EmptyObj(U), P, x), bad))

# [proof->req~clafer-constraint-denotation~1]
def op_obj_diff_empty_right(-U: Data, -P: U -> Type) ->
    SameObjSet(U, OpObj(U, Expr.DifferenceOp{}, P, EmptyObj(U)), P):
  (x => d => fst_t(P(x), Empty -> Empty, d),
   x => p => (p, bad => bad))

# [proof->req~clafer-constraint-denotation~1]
def op_obj_inter_empty_left(-U: Data, -P: U -> Type) ->
    SameObjSet(U, OpObj(U, Expr.IntersectionOp{}, EmptyObj(U), P), EmptyObj(U)):
  (x => d => fst_t(Empty, P(x), d),
   x => bad => Index.absurd(OpObj(U, Expr.IntersectionOp{}, EmptyObj(U), P, x), bad))

# [proof->req~clafer-constraint-denotation~1]
def op_obj_inter_empty_right(-U: Data, -P: U -> Type) ->
    SameObjSet(U, OpObj(U, Expr.IntersectionOp{}, P, EmptyObj(U)), EmptyObj(U)):
  (x => d => snd_t(P(x), Empty, d),
   x => bad => Index.absurd(OpObj(U, Expr.IntersectionOp{}, P, EmptyObj(U), x), bad))

# [proof->req~clafer-constraint-denotation~1]
def op_rel_union_empty_left(-U: Data, -R: U -> U -> Type) ->
    SameRelSet(U, OpRel(U, Expr.UnionOp{}, EmptyRel(U), R), R):
  (x => y => e => either_elim_left(R(x, y), e), x => y => r => Inr{r})

# [proof->req~clafer-constraint-denotation~1]
def op_rel_union_empty_right(-U: Data, -R: U -> U -> Type) ->
    SameRelSet(U, OpRel(U, Expr.UnionOp{}, R, EmptyRel(U)), R):
  (x => y => e => either_elim_right(R(x, y), e), x => y => r => Inl{r})

# [proof->req~clafer-constraint-denotation~1]
def op_rel_diff_empty_left(-U: Data, -R: U -> U -> Type) ->
    SameRelSet(U, OpRel(U, Expr.DifferenceOp{}, EmptyRel(U), R), EmptyRel(U)):
  (x => y => d => fst_t(Empty, R(x, y) -> Empty, d),
   x => y => bad => Index.absurd(OpRel(U, Expr.DifferenceOp{}, EmptyRel(U), R, x, y), bad))

# [proof->req~clafer-constraint-denotation~1]
def op_rel_diff_empty_right(-U: Data, -R: U -> U -> Type) ->
    SameRelSet(U, OpRel(U, Expr.DifferenceOp{}, R, EmptyRel(U)), R):
  (x => y => d => fst_t(R(x, y), Empty -> Empty, d),
   x => y => r => (r, bad => bad))

# [proof->req~clafer-constraint-denotation~1]
def op_rel_inter_empty_left(-U: Data, -R: U -> U -> Type) ->
    SameRelSet(U, OpRel(U, Expr.IntersectionOp{}, EmptyRel(U), R), EmptyRel(U)):
  (x => y => d => fst_t(Empty, R(x, y), d),
   x => y => bad => Index.absurd(OpRel(U, Expr.IntersectionOp{}, EmptyRel(U), R, x, y), bad))

# [proof->req~clafer-constraint-denotation~1]
def op_rel_inter_empty_right(-U: Data, -R: U -> U -> Type) ->
    SameRelSet(U, OpRel(U, Expr.IntersectionOp{}, R, EmptyRel(U)), EmptyRel(U)):
  (x => y => d => snd_t(R(x, y), Empty, d),
   x => y => bad => Index.absurd(OpRel(U, Expr.IntersectionOp{}, R, EmptyRel(U), x, y), bad))

# Idempotence of union and self-difference emptiness (SoSyM D.4).
def either_idemp(-A: Type, e: Either<&1, &1, A, A>) -> A:
  match e:
    case Inl{a}: a
    case Inr{a}: a

def diff_self_empty(-A: Type, d: A & (A -> Empty)) -> Empty:
  match d:
    case (a, na): na(a)

# [proof->req~clafer-constraint-semantic-laws~1]
def op_obj_union_idemp(-U: Data, -P: U -> Type) ->
    SameObjSet(U, OpObj(U, Expr.UnionOp{}, P, P), P):
  (x => e => either_idemp(P(x), e), x => p => Inl{p})

# [proof->req~clafer-constraint-semantic-laws~1]
def op_rel_union_idemp(-U: Data, -R: U -> U -> Type) ->
    SameRelSet(U, OpRel(U, Expr.UnionOp{}, R, R), R):
  (x => y => e => either_idemp(R(x, y), e), x => y => r => Inl{r})

# [proof->req~clafer-constraint-semantic-laws~1]
def op_obj_diff_self(-U: Data, -P: U -> Type) ->
    SameObjSet(U, OpObj(U, Expr.DifferenceOp{}, P, P), EmptyObj(U)):
  (x => d => diff_self_empty(P(x), d),
   x => bad => Index.absurd(OpObj(U, Expr.DifferenceOp{}, P, P, x), bad))

# [proof->req~clafer-constraint-semantic-laws~1]
def op_rel_diff_self(-U: Data, -R: U -> U -> Type) ->
    SameRelSet(U, OpRel(U, Expr.DifferenceOp{}, R, R), EmptyRel(U)):
  (x => y => d => diff_self_empty(R(x, y), d),
   x => y => bad => Index.absurd(OpRel(U, Expr.DifferenceOp{}, R, R, x, y), bad))

# Relational image, join, and ambient span relation.
# [impl->req~clafer-constraint-denotation~1]
def RelImage(-U: Data, -P: U -> Type, -R: U -> U -> Type, y: U) -> Type:
  &x: U -> (P(x) & R(x, y))

# [impl->req~clafer-constraint-denotation~1]
def RelJoin(-U: Data, -R1: U -> U -> Type, -R2: U -> U -> Type, x: U, z: U) -> Type:
  &y: U -> (R1(x, y) & R2(y, z))

# [impl->req~clafer-constraint-denotation~1]
def AmbientRel(-U: Data, +a: Arrow.Code<U>, x: U, y: U) -> Type:
  Navigation.ArrowTraversal(U, a, x, y)

def rel_image_ambient_forward(-U: Data, +a: Arrow.Code<U>, -P: U -> Type, -y: U,
    img: RelImage(U, P, AmbientRel(U, a), y)) -> Navigation.ArrowImage(U, a, P, y):
  match img:
    case (+x, (mem, path)):
      Image.NavigationImage{x, path, mem}

def rel_image_ambient_backward(-U: Data, +a: Arrow.Code<U>, -P: U -> Type, -y: U,
    img: Navigation.ArrowImage(U, a, P, y)) -> RelImage(U, P, AmbientRel(U, a), y):
  match img:
    case Image.NavigationImage{x, path, mem}:
      (x, (mem, path))

# Direct extensional bridge between RelImage(-, AmbientRel(a)) and Navigation.ArrowImage(a, -).
# [proof->req~clafer-constraint-denotation~1]
def rel_image_ambient_eq(-U: Data, +a: Arrow.Code<U>, -P: U -> Type) ->
    SameObjSet(U, RelImage(U, P, AmbientRel(U, a)), Navigation.ArrowImage(U, a, P)):
  (y => img => rel_image_ambient_forward(U, a, P, y, img),
   y => img => rel_image_ambient_backward(U, a, P, y, img))

def rel_image_map_at(-U: Data, -P1: U -> Type, -P2: U -> Type,
    -R1: U -> U -> Type, -R2: U -> U -> Type,
    fp: SubsetObj(U, P1, P2), fr: SubsetRel(U, R1, R2),
    +y: U, +x: U, pair: P1(x) & R1(x, y)) -> RelImage(U, P2, R2, y):
  match pair:
    case (px, rxy):
      (x, (fp(x, px), fr(x, y, rxy)))

def rel_image_map(-U: Data, -P1: U -> Type, -P2: U -> Type,
    -R1: U -> U -> Type, -R2: U -> U -> Type,
    fp: SubsetObj(U, P1, P2), fr: SubsetRel(U, R1, R2),
    +y: U, img: RelImage(U, P1, R1, y)) -> RelImage(U, P2, R2, y):
  match img:
    case (+x, pair):
      rel_image_map_at(U, P1, P2, R1, R2, fp, fr, y, x, pair)

def rel_image_congr(-U: Data, -P1: U -> Type, -P2: U -> Type,
    -R1: U -> U -> Type, -R2: U -> U -> Type,
    hp: SameObjSet(U, P1, P2), hr: SameRelSet(U, R1, R2)) ->
    SameObjSet(U, RelImage(U, P1, R1), RelImage(U, P2, R2)):
  match hp:
    case (fp, bp):
      match hr:
        case (fr, br):
          (y => img => rel_image_map(U, P1, P2, R1, R2, fp, fr, y, img),
           y => img => rel_image_map(U, P2, P1, R2, R1, bp, br, y, img))

def rel_join_map_at(-U: Data, -R1: U -> U -> Type, -R2: U -> U -> Type,
    -S1: U -> U -> Type, -S2: U -> U -> Type,
    fr: SubsetRel(U, R1, R2), fs: SubsetRel(U, S1, S2),
    +x: U, +z: U, +y: U, pair: R1(x, y) & S1(y, z)) -> RelJoin(U, R2, S2, x, z):
  match pair:
    case (rxy, syz):
      (y, (fr(x, y, rxy), fs(y, z, syz)))

def rel_join_map(-U: Data, -R1: U -> U -> Type, -R2: U -> U -> Type,
    -S1: U -> U -> Type, -S2: U -> U -> Type,
    fr: SubsetRel(U, R1, R2), fs: SubsetRel(U, S1, S2),
    +x: U, +z: U, joined: RelJoin(U, R1, S1, x, z)) -> RelJoin(U, R2, S2, x, z):
  match joined:
    case (+y, pair):
      rel_join_map_at(U, R1, R2, S1, S2, fr, fs, x, z, y, pair)

def rel_join_congr(-U: Data, -R1: U -> U -> Type, -R2: U -> U -> Type,
    -S1: U -> U -> Type, -S2: U -> U -> Type,
    hr: SameRelSet(U, R1, R2), hs: SameRelSet(U, S1, S2)) ->
    SameRelSet(U, RelJoin(U, R1, S1), RelJoin(U, R2, S2)):
  match hr:
    case (fr, br):
      match hs:
        case (fs, bs):
          (x => z => j => rel_join_map(U, R1, R2, S1, S2, fr, fs, x, z, j),
           x => z => j => rel_join_map(U, R2, R1, S2, S1, br, bs, x, z, j))

def rel_image_empty_left_at(-U: Data, -R: U -> U -> Type, -y: U,
    img: RelImage(U, EmptyObj(U), R, y)) -> Empty:
  match img:
    case (x, (bad, rxy)): bad

def rel_image_empty_right_at(-U: Data, -P: U -> Type, -y: U,
    img: RelImage(U, P, EmptyRel(U), y)) -> Empty:
  match img:
    case (x, (px, bad)): bad

def rel_join_empty_left_at(-U: Data, -R: U -> U -> Type, -x: U, -z: U,
    j: RelJoin(U, EmptyRel(U), R, x, z)) -> Empty:
  match j:
    case (y, (bad, ryz)): bad

def rel_join_empty_right_at(-U: Data, -R: U -> U -> Type, -x: U, -z: U,
    j: RelJoin(U, R, EmptyRel(U), x, z)) -> Empty:
  match j:
    case (y, (rxy, bad)): bad

# [proof->req~clafer-constraint-denotation~1]
def rel_image_empty_left(-U: Data, -R: U -> U -> Type) ->
    SameObjSet(U, RelImage(U, EmptyObj(U), R), EmptyObj(U)):
  (y => img => rel_image_empty_left_at(U, R, y, img),
   y => bad => Index.absurd(RelImage(U, EmptyObj(U), R, y), bad))

# [proof->req~clafer-constraint-denotation~1]
def rel_image_empty_right(-U: Data, -P: U -> Type) ->
    SameObjSet(U, RelImage(U, P, EmptyRel(U)), EmptyObj(U)):
  (y => img => rel_image_empty_right_at(U, P, y, img),
   y => bad => Index.absurd(RelImage(U, P, EmptyRel(U), y), bad))

# [proof->req~clafer-constraint-denotation~1]
def rel_join_empty_left(-U: Data, -R: U -> U -> Type) ->
    SameRelSet(U, RelJoin(U, EmptyRel(U), R), EmptyRel(U)):
  (x => z => j => rel_join_empty_left_at(U, R, x, z, j),
   x => z => bad => Index.absurd(RelJoin(U, EmptyRel(U), R, x, z), bad))

# [proof->req~clafer-constraint-denotation~1]
def rel_join_empty_right(-U: Data, -R: U -> U -> Type) ->
    SameRelSet(U, RelJoin(U, R, EmptyRel(U)), EmptyRel(U)):
  (x => z => j => rel_join_empty_right_at(U, R, x, z, j),
   x => z => bad => Index.absurd(RelJoin(U, R, EmptyRel(U), x, z), bad))

# Associativity of image with relational join: P.(R1.R2) = (P.R1).R2.
def rel_image_join_fwd_mid(-U: Data, -P: U -> Type,
    -R1: U -> U -> Type, -R2: U -> U -> Type, -z: U, +x: U, px: P(x),
    +y: U, rpair: R1(x, y) & R2(y, z)) -> RelImage(U, RelImage(U, P, R1), R2, z):
  match rpair:
    case (r1xy, r2yz):
      (y, ((x, (px, r1xy)), r2yz))

def rel_image_join_fwd_pair(-U: Data, -P: U -> Type,
    -R1: U -> U -> Type, -R2: U -> U -> Type, -z: U, +x: U,
    pair: P(x) & RelJoin(U, R1, R2, x, z)) -> RelImage(U, RelImage(U, P, R1), R2, z):
  match pair:
    case (px, j):
      match j:
        case (+y, rpair):
          rel_image_join_fwd_mid(U, P, R1, R2, z, x, px, y, rpair)

def rel_image_join_forward(-U: Data, -P: U -> Type,
    -R1: U -> U -> Type, -R2: U -> U -> Type, -z: U,
    img: RelImage(U, P, RelJoin(U, R1, R2), z)) -> RelImage(U, RelImage(U, P, R1), R2, z):
  match img:
    case (+x, pair):
      rel_image_join_fwd_pair(U, P, R1, R2, z, x, pair)

def rel_image_join_bwd_mid(-U: Data, -P: U -> Type,
    -R1: U -> U -> Type, -R2: U -> U -> Type, -z: U, +y: U, r2yz: R2(y, z),
    +x: U, xpair: P(x) & R1(x, y)) -> RelImage(U, P, RelJoin(U, R1, R2), z):
  match xpair:
    case (px, r1xy):
      (x, (px, (y, (r1xy, r2yz))))

def rel_image_join_bwd_pair(-U: Data, -P: U -> Type,
    -R1: U -> U -> Type, -R2: U -> U -> Type, -z: U, +y: U,
    pair: RelImage(U, P, R1, y) & R2(y, z)) -> RelImage(U, P, RelJoin(U, R1, R2), z):
  match pair:
    case (img1, r2yz):
      match img1:
        case (+x, xpair):
          rel_image_join_bwd_mid(U, P, R1, R2, z, y, r2yz, x, xpair)

def rel_image_join_backward(-U: Data, -P: U -> Type,
    -R1: U -> U -> Type, -R2: U -> U -> Type, -z: U,
    img: RelImage(U, RelImage(U, P, R1), R2, z)) -> RelImage(U, P, RelJoin(U, R1, R2), z):
  match img:
    case (+y, pair):
      rel_image_join_bwd_pair(U, P, R1, R2, z, y, pair)

# [proof->req~clafer-constraint-semantic-laws~1]
def rel_image_join_assoc(-U: Data, -P: U -> Type,
    -R1: U -> U -> Type, -R2: U -> U -> Type) ->
    SameObjSet(U, RelImage(U, P, RelJoin(U, R1, R2)), RelImage(U, RelImage(U, P, R1), R2)):
  (z => img => rel_image_join_forward(U, P, R1, R2, z, img),
   z => img => rel_image_join_backward(U, P, R1, R2, z, img))

# ============================================================================
# 2. Relation-as-pair-set bridge
# ============================================================================

def PairPred(-U: Data, R: U -> U -> Type, p: ObjPair(U)) -> Type:
  match p:
    case Pair.LinkPair{x, y}: R(x, y)

def ProdPred(-A: Data, -B: Data, -P: A -> Type, -Q: B -> Type, p: Pair.LinkPair<A, B>) -> Type:
  match p:
    case Pair.LinkPair{x, y}: P(x) & Q(y)

def subset_rel_pair_at(-U: Data, -R: U -> U -> Type, -S: U -> U -> Type,
    sub: SubsetRel(U, R, S), +p: ObjPair(U), pr: PairPred(U, R, p)) -> PairPred(U, S, p):
  match p:
    case Pair.LinkPair{x, y}: sub(x, y, pr)

def subset_rel_to_pair_set(-U: Data, -R: U -> U -> Type, -S: U -> U -> Type,
    sub: SubsetRel(U, R, S)) -> SubsetObj(ObjPair(U), PairPred(U, R), PairPred(U, S)):
  p => pr => subset_rel_pair_at(U, R, S, sub, p, pr)

def subset_pair_set_to_rel(-U: Data, -R: U -> U -> Type, -S: U -> U -> Type,
    sub: SubsetObj(ObjPair(U), PairPred(U, R), PairPred(U, S))) -> SubsetRel(U, R, S):
  x => y => rxy => sub(Pair.LinkPair{x, y}, rxy)

def same_rel_to_pair_set(-U: Data, -R: U -> U -> Type, -S: U -> U -> Type,
    eq: SameRelSet(U, R, S)) -> SameObjSet(ObjPair(U), PairPred(U, R), PairPred(U, S)):
  match eq:
    case (forth, back):
      (subset_rel_to_pair_set(U, R, S, forth),
       subset_rel_to_pair_set(U, S, R, back))

def same_pair_set_to_rel(-U: Data, -R: U -> U -> Type, -S: U -> U -> Type,
    eq: SameObjSet(ObjPair(U), PairPred(U, R), PairPred(U, S))) -> SameRelSet(U, R, S):
  match eq:
    case (forth, back):
      (subset_pair_set_to_rel(U, R, S, forth),
       subset_pair_set_to_rel(U, S, R, back))

def pair_pred_op_to(-U: Data, op: Expr.SetOp, -R: U -> U -> Type, -S: U -> U -> Type,
    +p: ObjPair(U), m: PairPred(U, OpRel(U, op, R, S), p)) ->
    OpObj(ObjPair(U), op, PairPred(U, R), PairPred(U, S), p):
  match op p:
    case Expr.UnionOp{} Pair.LinkPair{x, y}: m
    case Expr.DifferenceOp{} Pair.LinkPair{x, y}: m
    case Expr.IntersectionOp{} Pair.LinkPair{x, y}: m

def pair_pred_op_from(-U: Data, op: Expr.SetOp, -R: U -> U -> Type, -S: U -> U -> Type,
    +p: ObjPair(U), m: OpObj(ObjPair(U), op, PairPred(U, R), PairPred(U, S), p)) ->
    PairPred(U, OpRel(U, op, R, S), p):
  match op p:
    case Expr.UnionOp{} Pair.LinkPair{x, y}: m
    case Expr.DifferenceOp{} Pair.LinkPair{x, y}: m
    case Expr.IntersectionOp{} Pair.LinkPair{x, y}: m

def pair_pred_op_eq(-U: Data, +op: Expr.SetOp, -R: U -> U -> Type, -S: U -> U -> Type) ->
    SameObjSet(ObjPair(U), PairPred(U, OpRel(U, op, R, S)),
      OpObj(ObjPair(U), op, PairPred(U, R), PairPred(U, S))):
  (p => m => pair_pred_op_to(U, op, R, S, p, m),
   p => m => pair_pred_op_from(U, op, R, S, p, m))

# ============================================================================
# 3. Finite vector utilities and batched predicate infrastructure
# ============================================================================

def vec_all_at(-A: Data, +n: Nat, +vec: Finite.Vec(A, n), -P: A -> Type) -> Type:
  match n:
    case 0n: Unit
    case 1n+p:
      match vec:
        case Finite.Cell{hd, tl}:
          P(hd) & vec_all_at(A, p, tl, P)

def VecAll(-A: Data, -P: A -> Type, +n: Nat, +vec: Finite.Vec(A, n)) -> Type:
  vec_all_at(A, n, vec, P)

def vec_all_get(-A: Data, -P: A -> Type, +n: Nat, +vec: Finite.Vec(A, n),
    all: VecAll(A, P, n, vec), +i: Index.At(n)) -> P(Finite.get(A, n, vec, i)):
  match n:
    case 0n: Index.absurd(P(Finite.get(A, 0n, vec, i)), i)
    case 1n+p:
      match vec:
        case Finite.Cell{hd, tl}:
          match all:
            case (phd, ptl):
              match i:
                case Index.ZeroIndex{}: phd
                case Index.NextIndex{j}: vec_all_get(A, P, p, tl, ptl, j)

def vec_all_transport(-A: Data, -P: A -> Type, +n: Nat,
    -xs: Finite.Vec(A, n), +ys: Finite.Vec(A, n),
    eq: {xs == ys : Finite.Vec(A, n)}, all: VecAll(A, P, n, xs)) -> VecAll(A, P, n, ys):
  %eq : VecAll(A, P, n, _)
  all

def vec_select(-A: Data, +n: Nat, +vec: Finite.Vec(A, n),
    +k: Nat, idxs: Finite.Vec(Index.At(n), k)) -> Finite.Vec(A, k):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match idxs:
        case Finite.Cell{i, rest}:
          Finite.Cell{Finite.get(A, n, vec, i), vec_select(A, n, vec, p, rest)}

def vec_replicate(-A: Data, +k: Nat, +a: A) -> Finite.Vec(A, k):
  match k:
    case 0n: Unit{}
    case 1n+p: Finite.Cell{a, vec_replicate(A, p, a)}

def get_vec_select(-A: Data, +n: Nat, +vec: Finite.Vec(A, n),
    +k: Nat, +idxs: Finite.Vec(Index.At(n), k), +r: Index.At(k)) ->
    {Finite.get(A, k, vec_select(A, n, vec, k, idxs), r) ==
     Finite.get(A, n, vec, Finite.get(Index.At(n), k, idxs, r)) : A}:
  match k:
    case 0n:
      Index.absurd(
        {Finite.get(A, 0n, vec_select(A, n, vec, 0n, idxs), r) ==
         Finite.get(A, n, vec, Finite.get(Index.At(n), 0n, idxs, r)) : A}, r)
    case 1n+p:
      match idxs:
        case Finite.Cell{i, rest}:
          match r:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{j}: get_vec_select(A, n, vec, p, rest, j)

def vec_select_compose(-A: Data, +n: Nat, +vec: Finite.Vec(A, n),
    +k: Nat, +idxs: Finite.Vec(Index.At(n), k),
    +m: Nat, +rs: Finite.Vec(Index.At(k), m)) ->
    {vec_select(A, k, vec_select(A, n, vec, k, idxs), m, rs) ==
     vec_select(A, n, vec, m, vec_select(Index.At(n), k, idxs, m, rs)) : Finite.Vec(A, m)}:
  match m:
    case 0n: {==}
    case 1n+p:
      match rs:
        case Finite.Cell{r, rest}:
          Finite.cell_equal(A, Finite.Vec(A, p),
            Finite.get(A, k, vec_select(A, n, vec, k, idxs), r),
            Finite.get(A, n, vec, Finite.get(Index.At(n), k, idxs, r)),
            vec_select(A, k, vec_select(A, n, vec, k, idxs), p, rest),
            vec_select(A, n, vec, p, vec_select(Index.At(n), k, idxs, p, rest)),
            get_vec_select(A, n, vec, k, idxs, r),
            vec_select_compose(A, n, vec, k, idxs, p, rest))

def vec_select_next_all(-A: Data, +p: Nat, +hd: A, +tl: Finite.Vec(A, p),
    +k: Nat, +idxs: Finite.Vec(Index.At(p), k)) ->
    {vec_select(A, 1n+p, Finite.Cell{hd, tl}, k, FiniteEmbedding.next_all(p, k, idxs)) ==
     vec_select(A, p, tl, k, idxs) : Finite.Vec(A, k)}:
  match k:
    case 0n: {==}
    case 1n+q:
      match idxs:
        case Finite.Cell{i, rest}:
          Finite.cell_equal(A, Finite.Vec(A, q),
            Finite.get(A, p, tl, i), Finite.get(A, p, tl, i),
            vec_select(A, 1n+p, Finite.Cell{hd, tl}, q, FiniteEmbedding.next_all(p, q, rest)),
            vec_select(A, p, tl, q, rest),
            {==},
            vec_select_next_all(A, p, hd, tl, q, rest))

def vec_select_indices(-A: Data, +n: Nat, +vec: Finite.Vec(A, n)) ->
    {vec_select(A, n, vec, n, FiniteEmbedding.indices(n)) == vec : Finite.Vec(A, n)}:
  match n:
    case 0n:
      match vec:
        case Unit{}: {==}
    case 1n+p:
      match vec:
        case Finite.Cell{hd, tl}:
          Finite.cell_equal(A, Finite.Vec(A, p), hd, hd,
            vec_select(A, 1n+p, Finite.Cell{hd, tl}, p, FiniteEmbedding.next_all(p, p, FiniteEmbedding.indices(p))),
            tl,
            {==},
            Equal.trans(Finite.Vec(A, p),
              vec_select(A, 1n+p, Finite.Cell{hd, tl}, p, FiniteEmbedding.next_all(p, p, FiniteEmbedding.indices(p))),
              vec_select(A, p, tl, p, FiniteEmbedding.indices(p)),
              tl,
              vec_select_next_all(A, p, hd, tl, p, FiniteEmbedding.indices(p)),
              vec_select_indices(A, p, tl)))

type HitIndex<-A: Data, +n: Nat, +vec: Finite.Vec(A, n), -a: A> is Data:
  HitIndex{+idx: Index.At(n), +eq: {Finite.get(A, n, vec, idx) == a : A}}

def VecHits(-A: Data, +n: Nat, +vec: Finite.Vec(A, n), +k: Nat, +xs: Finite.Vec(A, k)) -> Data:
  match k:
    case 0n: Unit
    case 1n+p:
      match xs:
        case Finite.Cell{x, xt}:
          Finite.Cell<HitIndex<A, n, vec, x>, VecHits(A, n, vec, p, xt)>

def hits_indices(-A: Data, +n: Nat, +vec: Finite.Vec(A, n), +k: Nat, +xs: Finite.Vec(A, k),
    hits: VecHits(A, n, vec, k, xs)) -> Finite.Vec(Index.At(n), k):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match xs:
        case Finite.Cell{x, xt}:
          match hits:
            case Finite.Cell{HitIndex{i, eq}, rest}:
              Finite.Cell{i, hits_indices(A, n, vec, p, xt, rest)}

def hits_get_eq(-A: Data, +n: Nat, +vec: Finite.Vec(A, n), +k: Nat, +xs: Finite.Vec(A, k),
    +hits: VecHits(A, n, vec, k, xs), +r: Index.At(k)) ->
    {Finite.get(A, n, vec, Finite.get(Index.At(n), k, hits_indices(A, n, vec, k, xs, hits), r)) ==
     Finite.get(A, k, xs, r) : A}:
  match k:
    case 0n:
      Index.absurd(
        {Finite.get(A, n, vec, Finite.get(Index.At(n), 0n, hits_indices(A, n, vec, 0n, xs, hits), r)) ==
         Finite.get(A, 0n, xs, r) : A}, r)
    case 1n+p:
      match xs:
        case Finite.Cell{x, xt}:
          match hits:
            case Finite.Cell{HitIndex{i, eq}, rest}:
              match r:
                case Index.ZeroIndex{}: eq
                case Index.NextIndex{j}: hits_get_eq(A, n, vec, p, xt, rest, j)

def hits_select_eq(-A: Data, +n: Nat, +vec: Finite.Vec(A, n), +k: Nat, +xs: Finite.Vec(A, k),
    +hits: VecHits(A, n, vec, k, xs)) ->
    {vec_select(A, n, vec, k, hits_indices(A, n, vec, k, xs, hits)) == xs : Finite.Vec(A, k)}:
  match k:
    case 0n:
      match xs:
        case Unit{}: {==}
    case 1n+p:
      match xs:
        case Finite.Cell{x, xt}:
          match hits:
            case Finite.Cell{HitIndex{i, eq}, rest}:
              Finite.cell_equal(A, Finite.Vec(A, p),
                Finite.get(A, n, vec, i), x,
                vec_select(A, n, vec, p, hits_indices(A, n, vec, p, xt, rest)), xt,
                eq, hits_select_eq(A, n, vec, p, xt, rest))

def AllTrue(+n: Nat, +pred: Finite.Vec(Bool, n), +k: Nat, +idxs: Finite.Vec(Index.At(n), k)) -> Data:
  match k:
    case 0n: Unit
    case 1n+p:
      match idxs:
        case Finite.Cell{i, rest}:
          Finite.Cell<{Finite.get(Bool, n, pred, i) == True{} : Bool}, AllTrue(n, pred, p, rest)>

def all_true_get(+n: Nat, +pred: Finite.Vec(Bool, n), +k: Nat, +idxs: Finite.Vec(Index.At(n), k),
    +at: AllTrue(n, pred, k, idxs), +r: Index.At(k)) ->
    {Finite.get(Bool, n, pred, Finite.get(Index.At(n), k, idxs, r)) == True{} : Bool}:
  match k:
    case 0n:
      Index.absurd({Finite.get(Bool, n, pred, Finite.get(Index.At(n), 0n, idxs, r)) == True{} : Bool}, r)
    case 1n+p:
      match idxs:
        case Finite.Cell{i, rest}:
          match at:
            case Finite.Cell{hd, tl}:
              match r:
                case Index.ZeroIndex{}: hd
                case Index.NextIndex{j}: all_true_get(n, pred, p, rest, tl, j)

def all_true_select(+n: Nat, +pred: Finite.Vec(Bool, n),
    +k: Nat, +idxs: Finite.Vec(Index.At(n), k), +at: AllTrue(n, pred, k, idxs),
    +m: Nat, +rs: Finite.Vec(Index.At(k), m)) ->
    AllTrue(n, pred, m, vec_select(Index.At(n), k, idxs, m, rs)):
  match m:
    case 0n: Unit{}
    case 1n+p:
      match rs:
        case Finite.Cell{r, rest}:
          Finite.Cell{all_true_get(n, pred, k, idxs, at, r), all_true_select(n, pred, k, idxs, at, p, rest)}

# Batched subset and equivalence predicates (support affine multi-element operations).
def BatchSubset(-A: Data, -P: A -> Type, -Q: A -> Type) -> Type:
  @+k: Nat -> @+xs: Finite.Vec(A, k) -> VecAll(A, P, k, xs) -> VecAll(A, Q, k, xs)

def BatchSubsetRetain(-A: Data, -P: A -> Type, -Q: A -> Type) -> Type:
  @+k: Nat -> @+xs: Finite.Vec(A, k) -> VecAll(A, P, k, xs) ->
    (VecAll(A, Q, k, xs) & VecAll(A, P, k, xs))

def BatchSame(-A: Data, -P: A -> Type, -Q: A -> Type) -> Type:
  BatchSubset(A, P, Q) & BatchSubset(A, Q, P)

def batch_subset_refl(-A: Data, -P: A -> Type) -> BatchSubset(A, P, P):
  k => xs => ps => ps

def batch_subset_trans(-A: Data, -P: A -> Type, -Q: A -> Type, -S: A -> Type,
    pq: BatchSubset(A, P, Q), qs: BatchSubset(A, Q, S)) -> BatchSubset(A, P, S):
  k => xs => ps => qs(k, xs, pq(k, xs, ps))

def batch_same_refl(-A: Data, -P: A -> Type) -> BatchSame(A, P, P):
  (batch_subset_refl(A, P), batch_subset_refl(A, P))

def batch_same_sym(-A: Data, -P: A -> Type, -Q: A -> Type,
    pq: BatchSame(A, P, Q)) -> BatchSame(A, Q, P):
  match pq:
    case (forth, back): (back, forth)

def batch_same_trans(-A: Data, -P: A -> Type, -Q: A -> Type, -S: A -> Type,
    pq: BatchSame(A, P, Q), qs: BatchSame(A, Q, S)) -> BatchSame(A, P, S):
  match pq:
    case (fp, bp):
      match qs:
        case (fq, bq):
          (batch_subset_trans(A, P, Q, S, fp, fq),
           batch_subset_trans(A, S, Q, P, bq, bp))

def batch_subset_to_single_step(-A: Data, -Q: A -> Type, -x: A,
    res: VecAll(A, Q, 1n, Finite.Cell{x, Unit{}})) -> Q(x):
  match res:
    case (qx, u): qx

def batch_subset_to_single(-A: Data, -P: A -> Type, -Q: A -> Type,
    sub: BatchSubset(A, P, Q)) -> SubsetObj(A, P, Q):
  x => px => batch_subset_to_single_step(A, Q, x, sub(1n, Finite.Cell{x, Unit{}}, (px, Unit{})))

def batch_same_to_single(-A: Data, -P: A -> Type, -Q: A -> Type,
    eq: BatchSame(A, P, Q)) -> SameObjSet(A, P, Q):
  match eq:
    case (forth, back):
      (batch_subset_to_single(A, P, Q, forth),
       batch_subset_to_single(A, Q, P, back))

def batch_subset_retain_drop(-A: Data, -P: A -> Type, -Q: A -> Type,
    sub: BatchSubsetRetain(A, P, Q)) -> BatchSubset(A, P, Q):
  k => xs => ps => fst_t(VecAll(A, Q, k, xs), VecAll(A, P, k, xs), sub(k, xs, ps))

def contains_dup(-U: Data, +v: Vertex.Code<U>, -x: U, h: Vertex.Contains(U, v, x)) ->
    Vertex.Contains(U, v, x) & Vertex.Contains(U, v, x):
  match v:
    case Vertex.Code{A, Fn.Code{emb}}:
      match h:
        case (+c, eq):
          +eq: {emb(Vertex.unbox(A, c)) == x : U} = eq
          ((c, eq), (c, eq))

def vec_all_contains_dup_combine(-U: Data, +v: Vertex.Code<U>, +p: Nat,
    +x: U, +xt: Finite.Vec(U, p),
    hd_pair: Vertex.Contains(U, v, x) & Vertex.Contains(U, v, x),
    tl_pair: VecAll(U, y => Vertex.Contains(U, v, y), p, xt) &
             VecAll(U, y => Vertex.Contains(U, v, y), p, xt)) ->
    VecAll(U, y => Vertex.Contains(U, v, y), 1n+p, Finite.Cell{x, xt}) &
    VecAll(U, y => Vertex.Contains(U, v, y), 1n+p, Finite.Cell{x, xt}):
  match hd_pair:
    case (hx1, hx2):
      match tl_pair:
        case (tl1, tl2): ((hx1, tl1), (hx2, tl2))

def vec_all_contains_dup(-U: Data, +v: Vertex.Code<U>, +k: Nat, +xs: Finite.Vec(U, k),
    all: VecAll(U, x => Vertex.Contains(U, v, x), k, xs)) ->
    VecAll(U, x => Vertex.Contains(U, v, x), k, xs) & VecAll(U, x => Vertex.Contains(U, v, x), k, xs):
  match k:
    case 0n: (Unit{}, Unit{})
    case 1n+p:
      match xs:
        case Finite.Cell{x, xt}:
          match all:
            case (hx, hxt):
              vec_all_contains_dup_combine(U, v, p, x, xt,
                contains_dup(U, v, x, hx),
                vec_all_contains_dup(U, v, p, xt, hxt))

def batch_subset_retain_vertex_contains(-U: Data, +v: Vertex.Code<U>) ->
    BatchSubsetRetain(U, x => Vertex.Contains(U, v, x), x => Vertex.Contains(U, v, x)):
  k => xs => all => vec_all_contains_dup(U, v, k, xs, all)

def vec_all_singleton_eq(-U: Data, -a: U, -b: U, +eq: {a == b : U},
    +k: Nat, +xs: Finite.Vec(U, k), all: VecAll(U, SingletonObj(U, a), k, xs)) ->
    VecAll(U, SingletonObj(U, b), k, xs):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match xs:
        case Finite.Cell{x, xt}:
          match all:
            case (ax, tl):
              (Equal.trans(U, b, a, x, Equal.sym(U, a, b, eq), ax),
               vec_all_singleton_eq(U, a, b, eq, p, xt, tl))

def batch_same_singleton_eq(-U: Data, -a: U, -b: U, +eq: {a == b : U}) ->
    BatchSame(U, SingletonObj(U, a), SingletonObj(U, b)):
  (k => xs => all => vec_all_singleton_eq(U, a, b, eq, k, xs, all),
   k => xs => all => vec_all_singleton_eq(U, b, a, Equal.sym(U, a, b, eq), k, xs, all))

def vec_all_rel_image_ambient_fwd(-U: Data, +a: Arrow.Code<U>, -P: U -> Type,
    +k: Nat, +ys: Finite.Vec(U, k), all: VecAll(U, RelImage(U, P, AmbientRel(U, a)), k, ys)) ->
    VecAll(U, Navigation.ArrowImage(U, a, P), k, ys):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match ys:
        case Finite.Cell{y, yt}:
          match all:
            case (hd, tl):
              (rel_image_ambient_forward(U, a, P, y, hd),
               vec_all_rel_image_ambient_fwd(U, a, P, p, yt, tl))

def vec_all_rel_image_ambient_bwd(-U: Data, +a: Arrow.Code<U>, -P: U -> Type,
    +k: Nat, +ys: Finite.Vec(U, k), all: VecAll(U, Navigation.ArrowImage(U, a, P), k, ys)) ->
    VecAll(U, RelImage(U, P, AmbientRel(U, a)), k, ys):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match ys:
        case Finite.Cell{y, yt}:
          match all:
            case (hd, tl):
              (rel_image_ambient_backward(U, a, P, y, hd),
               vec_all_rel_image_ambient_bwd(U, a, P, p, yt, tl))

def batch_same_rel_image_ambient(-U: Data, +a: Arrow.Code<U>, -P: U -> Type) ->
    BatchSame(U, RelImage(U, P, AmbientRel(U, a)), Navigation.ArrowImage(U, a, P)):
  (k => ys => all => vec_all_rel_image_ambient_fwd(U, a, P, k, ys, all),
   k => ys => all => vec_all_rel_image_ambient_bwd(U, a, P, k, ys, all))

def vec_all_rel_image_join_fwd(-U: Data, -P: U -> Type,
    -R1: U -> U -> Type, -R2: U -> U -> Type,
    +k: Nat, +zs: Finite.Vec(U, k),
    all: VecAll(U, RelImage(U, P, RelJoin(U, R1, R2)), k, zs)) ->
    VecAll(U, RelImage(U, RelImage(U, P, R1), R2), k, zs):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match zs:
        case Finite.Cell{z, zt}:
          match all:
            case (hd, tl):
              (rel_image_join_forward(U, P, R1, R2, z, hd),
               vec_all_rel_image_join_fwd(U, P, R1, R2, p, zt, tl))

def vec_all_rel_image_join_bwd(-U: Data, -P: U -> Type,
    -R1: U -> U -> Type, -R2: U -> U -> Type,
    +k: Nat, +zs: Finite.Vec(U, k),
    all: VecAll(U, RelImage(U, RelImage(U, P, R1), R2), k, zs)) ->
    VecAll(U, RelImage(U, P, RelJoin(U, R1, R2)), k, zs):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match zs:
        case Finite.Cell{z, zt}:
          match all:
            case (hd, tl):
              (rel_image_join_backward(U, P, R1, R2, z, hd),
               vec_all_rel_image_join_bwd(U, P, R1, R2, p, zt, tl))

def batch_same_rel_image_join_assoc(-U: Data, -P: U -> Type,
    -R1: U -> U -> Type, -R2: U -> U -> Type) ->
    BatchSame(U, RelImage(U, P, RelJoin(U, R1, R2)), RelImage(U, RelImage(U, P, R1), R2)):
  (k => zs => all => vec_all_rel_image_join_fwd(U, P, R1, R2, k, zs, all),
   k => zs => all => vec_all_rel_image_join_bwd(U, P, R1, R2, k, zs, all))

# ============================================================================
# 4. Constructive finite cardinality (HasCard, NotFinite, CardResult)
# ============================================================================

def BatchSound(-A: Data, -P: A -> Type, +n: Nat, +vec: Finite.Vec(A, n)) -> Type:
  @+k: Nat -> @+idxs: Finite.Vec(Index.At(n), k) ->
    VecAll(A, P, k, vec_select(A, n, vec, k, idxs))

def VecInjective(-A: Data, +n: Nat, +vec: Finite.Vec(A, n)) -> Type:
  @+i: Index.At(n) -> @+j: Index.At(n) ->
    {Finite.get(A, n, vec, i) == Finite.get(A, n, vec, j) : A} ->
    {i == j : Index.At(n)}

def BatchCover(-A: Data, -P: A -> Type, +n: Nat, +vec: Finite.Vec(A, n)) -> Type:
  @+k: Nat -> @+xs: Finite.Vec(A, k) -> VecAll(A, P, k, xs) ->
    VecHits(A, n, vec, k, xs)

# [impl->req~clafer-constraint-denotation~1]
def HasCardAt(-A: Data, -P: A -> Type, +n: Nat, +vec: Finite.Vec(A, n)) -> Type:
  BatchSound(A, P, n, vec) & (VecInjective(A, n, vec) & BatchCover(A, P, n, vec))

# [impl->req~clafer-constraint-denotation~1]
def HasCard(-A: Data, -P: A -> Type, +n: Nat) -> Type:
  &vec: Finite.Vec(A, n) -> HasCardAt(A, P, n, vec)

# [impl->req~clafer-constraint-denotation~1]
def NotFinite(-A: Data, -P: A -> Type) -> Type:
  @+n: Nat -> HasCard(A, P, n) -> Empty

def card_result_at(-A: Data, res: Maybe<&2, Z.Integer>, -P: A -> Type) -> Type:
  match res:
    case None{}: NotFinite(A, P)
    case Some{z}:
      match z:
        case Z.Nonnegative{n}: HasCard(A, P, n)
        case Z.Negative{k}: Empty

# [impl->req~clafer-constraint-denotation~1]
def CardResult(-A: Data, -P: A -> Type, res: Maybe<&2, Z.Integer>) -> Type:
  card_result_at(A, res, P)

def vec_all_single_head(-A: Data, -P: A -> Type, -x: A,
    all: VecAll(A, P, 1n, Finite.Cell{x, Unit{}})) -> P(x):
  match all:
    case (px, u): px

def hits_single_head(-A: Data, +n: Nat, +vec: Finite.Vec(A, n), -a: A,
    hits: VecHits(A, n, vec, 1n, Finite.Cell{a, Unit{}})) ->
    &i: Index.At(n) -> {Finite.get(A, n, vec, i) == a : A}:
  match hits:
    case Finite.Cell{HitIndex{i, eq}, u}: (i, eq)

def has_card_sound_at(-A: Data, -P: A -> Type, +n: Nat, +vec: Finite.Vec(A, n),
    bs: BatchSound(A, P, n, vec), +i: Index.At(n)) -> P(Finite.get(A, n, vec, i)):
  vec_all_single_head(A, P, Finite.get(A, n, vec, i), bs(1n, Finite.Cell{i, Unit{}}))

def has_card_sound_all(-A: Data, -P: A -> Type, +n: Nat, +vec: Finite.Vec(A, n),
    bs: BatchSound(A, P, n, vec)) -> VecAll(A, P, n, vec):
  vec_all_transport(A, P, n,
    vec_select(A, n, vec, n, FiniteEmbedding.indices(n)), vec,
    vec_select_indices(A, n, vec),
    bs(n, FiniteEmbedding.indices(n)))

def has_card_cover_at(-A: Data, -P: A -> Type, +n: Nat, +vec: Finite.Vec(A, n),
    cover: BatchCover(A, P, n, vec), +a: A, pa: P(a)) ->
    &i: Index.At(n) -> {Finite.get(A, n, vec, i) == a : A}:
  hits_single_head(A, n, vec, a, cover(1n, Finite.Cell{a, Unit{}}, (pa, Unit{})))

# Cardinality uniqueness via DPGraph/navigation/FiniteEmbedding.to_le + OrderNat.antisymm.
def idx_map_relation(+m: Nat, +n: Nat, +idx_vec: Finite.Vec(Index.At(n), m)) ->
    Iso.Code<Index.At(m), Index.At(n)>:
  Iso.Code{i => j => {Finite.get(Index.At(n), m, idx_vec, i) == j : Index.At(n)}}

def idx_map_related(+m: Nat, +n: Nat, +idx_vec: Finite.Vec(Index.At(n), m),
    +k: Nat, +xs: Finite.Vec(Index.At(m), k)) ->
    Batch.Related(Unit, Unit, Index.At(m), Index.At(n),
      Embedding.point(Index.At(m)), Embedding.point(Index.At(n)),
      idx_map_relation(m, n, idx_vec), k, xs, vec_select(Index.At(n), m, idx_vec, k, xs)):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match xs:
        case Finite.Cell{x, xt}:
          Finite.Cell{
            Iso.Rel{Iso.Witness{{==}}, Ends.Ends{{==}, {==}}},
            idx_map_related(m, n, idx_vec, p, xt)}

def idx_map_out(+m: Nat, +n: Nat, +idx_vec: Finite.Vec(Index.At(n), m),
    -x: Index.At(m), -x2: Index.At(m), -y: Index.At(n), -y2: Index.At(n),
    same: {x == x2 : Index.At(m)},
    first: Iso.Rel<Unit, Unit, Index.At(m), Index.At(n),
      Embedding.point(Index.At(m)), Embedding.point(Index.At(n)), idx_map_relation(m, n, idx_vec), x, y>,
    second: Iso.Rel<Unit, Unit, Index.At(m), Index.At(n),
      Embedding.point(Index.At(m)), Embedding.point(Index.At(n)), idx_map_relation(m, n, idx_vec), x2, y2>) ->
    {y == y2 : Index.At(n)}:
  match first second:
    case Iso.Rel{Iso.Witness{one}, e1} Iso.Rel{Iso.Witness{two}, e2}:
      Equal.trans(Index.At(n), y, Finite.get(Index.At(n), m, idx_vec, x), y2,
        Equal.sym(Index.At(n), Finite.get(Index.At(n), m, idx_vec, x), y, one),
        Equal.trans(Index.At(n), Finite.get(Index.At(n), m, idx_vec, x),
          Finite.get(Index.At(n), m, idx_vec, x2), y2,
          Equal.cong(Index.At(m), Index.At(n), i => Finite.get(Index.At(n), m, idx_vec, i), x, x2, same),
          two))

def hits_embedding_into(-A: Data, +m: Nat, +n: Nat,
    +vm: Finite.Vec(A, m), +vn: Finite.Vec(A, n),
    +hits: VecHits(A, n, vn, m, vm),
    inj_m: VecInjective(A, m, vm),
    +i: Index.At(m), +i2: Index.At(m), -j: Index.At(n), -j2: Index.At(n),
    same: {j == j2 : Index.At(n)},
    first: Iso.Rel<Unit, Unit, Index.At(m), Index.At(n),
      Embedding.point(Index.At(m)), Embedding.point(Index.At(n)),
      idx_map_relation(m, n, hits_indices(A, n, vn, m, vm, hits)), i, j>,
    second: Iso.Rel<Unit, Unit, Index.At(m), Index.At(n),
      Embedding.point(Index.At(m)), Embedding.point(Index.At(n)),
      idx_map_relation(m, n, hits_indices(A, n, vn, m, vm, hits)), i2, j2>) ->
    {i == i2 : Index.At(m)}:
  match first second:
    case Iso.Rel{Iso.Witness{one}, e1} Iso.Rel{Iso.Witness{two}, e2}:
      +idx_vec: Finite.Vec(Index.At(n), m) = hits_indices(A, n, vn, m, vm, hits)
      +idx_eq: {Finite.get(Index.At(n), m, idx_vec, i) == Finite.get(Index.At(n), m, idx_vec, i2) : Index.At(n)} =
        Equal.trans(Index.At(n), Finite.get(Index.At(n), m, idx_vec, i), j,
          Finite.get(Index.At(n), m, idx_vec, i2),
          one,
          Equal.trans(Index.At(n), j, j2, Finite.get(Index.At(n), m, idx_vec, i2),
            same,
            Equal.sym(Index.At(n), Finite.get(Index.At(n), m, idx_vec, i2), j2, two)))
      +elem_eq: {Finite.get(A, m, vm, i) == Finite.get(A, m, vm, i2) : A} =
        Equal.trans(A, Finite.get(A, m, vm, i),
          Finite.get(A, n, vn, Finite.get(Index.At(n), m, idx_vec, i)),
          Finite.get(A, m, vm, i2),
          Equal.sym(A, Finite.get(A, n, vn, Finite.get(Index.At(n), m, idx_vec, i)),
            Finite.get(A, m, vm, i), hits_get_eq(A, n, vn, m, vm, hits, i)),
          Equal.trans(A,
            Finite.get(A, n, vn, Finite.get(Index.At(n), m, idx_vec, i)),
            Finite.get(A, n, vn, Finite.get(Index.At(n), m, idx_vec, i2)),
            Finite.get(A, m, vm, i2),
            Equal.cong(Index.At(n), A, k => Finite.get(A, n, vn, k),
              Finite.get(Index.At(n), m, idx_vec, i),
              Finite.get(Index.At(n), m, idx_vec, i2), idx_eq),
            hits_get_eq(A, n, vn, m, vm, hits, i2)))
      inj_m(i, i2, elem_eq)

def hits_to_embedding(-A: Data, +m: Nat, +n: Nat,
    +vm: Finite.Vec(A, m), +vn: Finite.Vec(A, n),
    +hits: VecHits(A, n, vn, m, vm),
    inj_m: VecInjective(A, m, vm)) ->
    Embedding.Embedding<Index.At(m), Index.At(n), Index.At(m), Index.At(n),
      Fn.identity(Index.At(m)), Fn.identity(Index.At(n))>:
  +idx_vec: Finite.Vec(Index.At(n), m) = hits_indices(A, n, vn, m, vm, hits)
  Embedding.Embedding{
    idx_map_relation(m, n, idx_vec),
    k => xs => (vec_select(Index.At(n), m, idx_vec, k, xs), idx_map_related(m, n, idx_vec, k, xs)),
    x => x2 => y => y2 => same => f1 => f2 => idx_map_out(m, n, idx_vec, x, x2, y, y2, same, f1, f2),
    x => x2 => y => y2 => same => f1 => f2 => hits_embedding_into(A, m, n, vm, vn, hits, inj_m, x, x2, y, y2, same, f1, f2)}

def has_card_le(-A: Data, -P: A -> Type, +m: Nat, +n: Nat,
    +vm: Finite.Vec(A, m), bs_m: BatchSound(A, P, m, vm), inj_m: VecInjective(A, m, vm),
    +vn: Finite.Vec(A, n), cover_n: BatchCover(A, P, n, vn)) -> Order.LE(m, n):
  +hits: VecHits(A, n, vn, m, vm) = cover_n(m, vm, has_card_sound_all(A, P, m, vm, bs_m))
  FiniteEmbedding.to_le(m, n, hits_to_embedding(A, m, n, vm, vn, hits, inj_m))

# Single-copy uniqueness of finite cardinality: hm and hn each split cleanly into
# (sound, inj) for one direction and cover for the other.
# [proof->req~clafer-constraint-semantic-laws~1]
def finite_card_unique(-A: Data, -P: A -> Type, +m: Nat, +n: Nat,
    hm: HasCard(A, P, m), hn: HasCard(A, P, n)) -> {m == n : Nat}:
  match hm:
    case (+vm, (bs_m, (inj_m, cover_m))):
      match hn:
        case (+vn, (bs_n, (inj_n, cover_n))):
          OrderNat.antisymm(m, n,
            has_card_le(A, P, m, n, vm, bs_m, inj_m, vn, cover_n),
            has_card_le(A, P, n, m, vn, bs_n, inj_n, vm, cover_m))

# [proof->req~clafer-constraint-semantic-laws~1]
def finite_card_finite(-A: Data, -P: A -> Type, +n: Nat,
    hc: HasCard(A, P, n)) -> CardResult(A, P, Some{Z.Nonnegative{n}}):
  hc

# [proof->req~clafer-constraint-semantic-laws~1]
def finite_card_infinite(-A: Data, -P: A -> Type,
    nf: NotFinite(A, P)) -> CardResult(A, P, None{}):
  nf

# [proof->req~clafer-constraint-semantic-laws~1]
def card_result_unique(-A: Data, -P: A -> Type,
    +first: Maybe<&2, Z.Integer>, +second: Maybe<&2, Z.Integer>,
    a: CardResult(A, P, first), b: CardResult(A, P, second)) ->
    {first == second : Maybe<&2, Z.Integer>}:
  match first second:
    case None{} None{}: {==}
    case None{} Some{Z.Nonnegative{n}}:
      Index.absurd({None{} == Some{Z.Nonnegative{n}} : Maybe<&2, Z.Integer>}, a(n, b))
    case None{} Some{Z.Negative{k}}:
      Index.absurd({None{} == Some{Z.Negative{k}} : Maybe<&2, Z.Integer>}, b)
    case Some{Z.Nonnegative{m}} None{}:
      Index.absurd({Some{Z.Nonnegative{m}} == None{} : Maybe<&2, Z.Integer>}, b(m, a))
    case Some{Z.Negative{k}} None{}:
      Index.absurd({Some{Z.Negative{k}} == None{} : Maybe<&2, Z.Integer>}, a)
    case Some{Z.Nonnegative{m}} Some{Z.Nonnegative{n}}:
      Equal.cong(Nat, Maybe<&2, Z.Integer>, k => Some{Z.Nonnegative{k}}, m, n,
        finite_card_unique(A, P, m, n, a, b))
    case Some{Z.Nonnegative{m}} Some{Z.Negative{k}}:
      Index.absurd({Some{Z.Nonnegative{m}} == Some{Z.Negative{k}} : Maybe<&2, Z.Integer>}, b)
    case Some{Z.Negative{k}} Some{Z.Nonnegative{n}}:
      Index.absurd({Some{Z.Negative{k}} == Some{Z.Nonnegative{n}} : Maybe<&2, Z.Integer>}, a)
    case Some{Z.Negative{k1}} Some{Z.Negative{k2}}:
      Index.absurd({Some{Z.Negative{k1}} == Some{Z.Negative{k2}} : Maybe<&2, Z.Integer>}, a)

# Empty, singleton, nonempty, and extensional transport cardinality laws.
def empty_batch_sound(-A: Data, -P: A -> Type, +k: Nat, +idxs: Finite.Vec(Index.At(0n), k)) ->
    VecAll(A, P, k, vec_select(A, 0n, Unit{}, k, idxs)):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match idxs:
        case Finite.Cell{bad, rest}:
          Index.absurd(VecAll(A, P, 1n+p, vec_select(A, 0n, Unit{}, 1n+p, Finite.Cell{bad, rest})), bad)

def empty_batch_cover(-A: Data, -P: A -> Type,
    emp: @+a: A -> P(a) -> Empty,
    +k: Nat, +xs: Finite.Vec(A, k), all: VecAll(A, P, k, xs)) ->
    VecHits(A, 0n, Unit{}, k, xs):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match xs:
        case Finite.Cell{hd, tl}:
          match all:
            case (phd, ptl):
              Index.absurd(VecHits(A, 0n, Unit{}, 1n+p, Finite.Cell{hd, tl}), emp(hd, phd))

# [proof->req~clafer-constraint-semantic-laws~1]
def has_card_zero_of_empty(-A: Data, -P: A -> Type,
    emp: @+a: A -> P(a) -> Empty) -> HasCard(A, P, 0n):
  (Unit{},
   (k => idxs => empty_batch_sound(A, P, k, idxs),
    (i => j => same => Index.absurd({i == j : Index.At(0n)}, i),
     k => xs => all => empty_batch_cover(A, P, emp, k, xs, all))))

# [proof->req~clafer-constraint-semantic-laws~1]
def has_card_of_empty_obj(-A: Data) -> HasCard(A, EmptyObj(A), 0n):
  has_card_zero_of_empty(A, EmptyObj(A), a => bad => bad)

def hit_zero_empty(-A: Data, -vec: Finite.Vec(A, 0n), -a: A,
    hit: &i: Index.At(0n) -> {Finite.get(A, 0n, vec, i) == a : A}) -> Empty:
  match hit:
    case (bad, eq): bad

# [proof->req~clafer-constraint-semantic-laws~1]
def has_card_zero_to_empty(-A: Data, -P: A -> Type,
    h0: HasCard(A, P, 0n)) -> @+a: A -> P(a) -> Empty:
  match h0:
    case (+vec, (bs, (inj, cover))):
      a => pa => hit_zero_empty(A, vec, a, has_card_cover_at(A, P, 0n, vec, cover, a, pa))

# [proof->req~clafer-constraint-semantic-laws~1]
def has_card_eq_zero_of_empty(-A: Data, -P: A -> Type, +n: Nat,
    hn: HasCard(A, P, n), emp: @+a: A -> P(a) -> Empty) -> {n == 0n : Nat}:
  finite_card_unique(A, P, n, 0n, hn, has_card_zero_of_empty(A, P, emp))

def transport_has_card_nat(-A: Data, -P: A -> Type, +m: Nat, +n: Nat,
    eq: {m == n : Nat}, hm: HasCard(A, P, m)) -> HasCard(A, P, n):
  %eq : HasCard(A, P, _)
  hm

# [proof->req~clafer-constraint-semantic-laws~1]
def has_card_empty_of_eq_zero(-A: Data, -P: A -> Type, +n: Nat,
    hn: HasCard(A, P, n), eq0: {n == 0n : Nat}) -> @+a: A -> P(a) -> Empty:
  has_card_zero_to_empty(A, P, transport_has_card_nat(A, P, n, 0n, eq0, hn))

def singleton_batch_sound(-A: Data, +a: A, +k: Nat, +idxs: Finite.Vec(Index.At(1n), k)) ->
    VecAll(A, SingletonObj(A, a), k, vec_select(A, 1n, Finite.Cell{a, Unit{}}, k, idxs)):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match idxs:
        case Finite.Cell{i, rest}:
          match i:
            case Index.ZeroIndex{}:
              ({==}, singleton_batch_sound(A, a, p, rest))
            case Index.NextIndex{bad}:
              Index.absurd(
                VecAll(A, SingletonObj(A, a), 1n+p,
                  vec_select(A, 1n, Finite.Cell{a, Unit{}}, 1n+p, Finite.Cell{Index.NextIndex{bad}, rest})),
                bad)

def singleton_vec_inj(-A: Data, +a: A, +i: Index.At(1n), +j: Index.At(1n),
    same: {Finite.get(A, 1n, Finite.Cell{a, Unit{}}, i) == Finite.get(A, 1n, Finite.Cell{a, Unit{}}, j) : A}) ->
    {i == j : Index.At(1n)}:
  match i j:
    case Index.ZeroIndex{} Index.ZeroIndex{}: {==}
    case Index.ZeroIndex{} Index.NextIndex{bad}: Index.absurd({Index.ZeroIndex{} == Index.NextIndex{bad} : Index.At(1n)}, bad)
    case Index.NextIndex{bad} _: Index.absurd({Index.NextIndex{bad} == j : Index.At(1n)}, bad)

def singleton_batch_cover(-A: Data, +a: A, +k: Nat, +xs: Finite.Vec(A, k),
    all: VecAll(A, SingletonObj(A, a), k, xs)) ->
    VecHits(A, 1n, Finite.Cell{a, Unit{}}, k, xs):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match xs:
        case Finite.Cell{x, xt}:
          match all:
            case (eq_x, rest):
              Finite.Cell{HitIndex{Index.ZeroIndex{}, eq_x}, singleton_batch_cover(A, a, p, xt, rest)}

# [proof->req~clafer-constraint-semantic-laws~1]
def has_card_one_of_singleton(-A: Data, +a: A) -> HasCard(A, SingletonObj(A, a), 1n):
  (Finite.Cell{a, Unit{}},
   (k => idxs => singleton_batch_sound(A, a, k, idxs),
    (i => j => same => singleton_vec_inj(A, a, i, j, same),
     k => xs => all => singleton_batch_cover(A, a, k, xs, all))))

def two_batch_sound(-A: Data, +a: A, +b: A, +k: Nat, +idxs: Finite.Vec(Index.At(2n), k)) ->
    VecAll(A, OpObj(A, Expr.UnionOp{}, SingletonObj(A, a), SingletonObj(A, b)), k,
      vec_select(A, 2n, Finite.pair(A, a, b), k, idxs)):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match idxs:
        case Finite.Cell{i, rest}:
          match i:
            case Index.ZeroIndex{}:
              (Inl{{==}}, two_batch_sound(A, a, b, p, rest))
            case Index.NextIndex{Index.ZeroIndex{}}:
              (Inr{{==}}, two_batch_sound(A, a, b, p, rest))
            case Index.NextIndex{Index.NextIndex{bad}}:
              Index.absurd(
                VecAll(A, OpObj(A, Expr.UnionOp{}, SingletonObj(A, a), SingletonObj(A, b)), 1n+p,
                  vec_select(A, 2n, Finite.pair(A, a, b), 1n+p,
                    Finite.Cell{Index.NextIndex{Index.NextIndex{bad}}, rest})),
                bad)

def two_vec_inj(-A: Data, +a: A, +b: A, neq: {a == b : A} -> Empty,
    +i: Index.At(2n), +j: Index.At(2n),
    same: {Finite.get(A, 2n, Finite.pair(A, a, b), i) ==
           Finite.get(A, 2n, Finite.pair(A, a, b), j) : A}) -> {i == j : Index.At(2n)}:
  match i j:
    case Index.ZeroIndex{} Index.ZeroIndex{}: {==}
    case Index.ZeroIndex{} Index.NextIndex{Index.ZeroIndex{}}:
      Index.absurd({Index.ZeroIndex{} == Index.NextIndex{Index.ZeroIndex{}} : Index.At(2n)}, neq(same))
    case Index.ZeroIndex{} Index.NextIndex{Index.NextIndex{bad}}:
      Index.absurd({Index.ZeroIndex{} == Index.NextIndex{Index.NextIndex{bad}} : Index.At(2n)}, bad)
    case Index.NextIndex{Index.ZeroIndex{}} Index.ZeroIndex{}:
      Index.absurd({Index.NextIndex{Index.ZeroIndex{}} == Index.ZeroIndex{} : Index.At(2n)},
        neq(Equal.sym(A, b, a, same)))
    case Index.NextIndex{Index.ZeroIndex{}} Index.NextIndex{Index.ZeroIndex{}}: {==}
    case Index.NextIndex{Index.ZeroIndex{}} Index.NextIndex{Index.NextIndex{bad}}:
      Index.absurd({Index.NextIndex{Index.ZeroIndex{}} == Index.NextIndex{Index.NextIndex{bad}} : Index.At(2n)}, bad)
    case Index.NextIndex{Index.NextIndex{bad}} _:
      Index.absurd({Index.NextIndex{Index.NextIndex{bad}} == j : Index.At(2n)}, bad)

def two_batch_cover(-A: Data, +a: A, +b: A, +k: Nat, +xs: Finite.Vec(A, k),
    all: VecAll(A, OpObj(A, Expr.UnionOp{}, SingletonObj(A, a), SingletonObj(A, b)), k, xs)) ->
    VecHits(A, 2n, Finite.pair(A, a, b), k, xs):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match xs:
        case Finite.Cell{x, xt}:
          match all:
            case (hd, tl):
              match hd:
                case Inl{eq_a}:
                  Finite.Cell{HitIndex{Index.ZeroIndex{}, eq_a}, two_batch_cover(A, a, b, p, xt, tl)}
                case Inr{eq_b}:
                  Finite.Cell{HitIndex{Index.NextIndex{Index.ZeroIndex{}}, eq_b}, two_batch_cover(A, a, b, p, xt, tl)}

# Two distinct elements form a set of constructive cardinality 2.
# [proof->req~clafer-constraint-semantic-laws~1]
def has_card_two_of_distinct(-A: Data, +a: A, +b: A, neq: {a == b : A} -> Empty) ->
    HasCard(A, OpObj(A, Expr.UnionOp{}, SingletonObj(A, a), SingletonObj(A, b)), 2n):
  (Finite.pair(A, a, b),
   (k => idxs => two_batch_sound(A, a, b, k, idxs),
    (i => j => same => two_vec_inj(A, a, b, neq, i, j, same),
     k => xs => all => two_batch_cover(A, a, b, k, xs, all))))

def hits_one_to_singleton(-A: Data, +a: A, +k: Nat, +xs: Finite.Vec(A, k),
    hits: VecHits(A, 1n, Finite.Cell{a, Unit{}}, k, xs)) ->
    VecAll(A, SingletonObj(A, a), k, xs):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match xs:
        case Finite.Cell{x, xt}:
          match hits:
            case Finite.Cell{HitIndex{idx, eq}, rest}:
              match idx:
                case Index.ZeroIndex{}:
                  (eq, hits_one_to_singleton(A, a, p, xt, rest))
                case Index.NextIndex{bad}:
                  Index.absurd(VecAll(A, SingletonObj(A, a), 1n+p, Finite.Cell{x, xt}), bad)

def transport_pred(-A: Data, -P: A -> Type, -a: A, -x: A,
    eq: {a == x : A}, pa: P(a)) -> P(x):
  %eq : P(_)
  pa

def vec_all_singleton_to_pred(-A: Data, -P: A -> Type, +a: A, +k: Nat, +xs: Finite.Vec(A, k),
    eqs: VecAll(A, SingletonObj(A, a), k, xs),
    pas: VecAll(A, P, k, vec_select(A, 1n, Finite.Cell{a, Unit{}}, k, vec_replicate(Index.At(1n), k, Index.ZeroIndex{})))) ->
    VecAll(A, P, k, xs):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match xs:
        case Finite.Cell{x, xt}:
          match eqs:
            case (eq_x, rest_eqs):
              match pas:
                case (pa, rest_pas):
                  (transport_pred(A, P, a, x, eq_x, pa),
                   vec_all_singleton_to_pred(A, P, a, p, xt, rest_eqs, rest_pas))

# [proof->req~clafer-constraint-semantic-laws~1]
def has_card_one_to_batch_same(-A: Data, -P: A -> Type,
    h1: HasCard(A, P, 1n)) -> &a: A -> BatchSame(A, P, SingletonObj(A, a)):
  match h1:
    case (Finite.Cell{+a, Unit{}}, (bs, (inj, cover))):
      (a,
       (k => xs => ps => hits_one_to_singleton(A, a, k, xs, cover(k, xs, ps)),
        k => xs => eqs =>
          vec_all_singleton_to_pred(A, P, a, k, xs, eqs,
            bs(k, vec_replicate(Index.At(1n), k, Index.ZeroIndex{})))))

def one_batch_to_single(-A: Data, -P: A -> Type,
    res: &a: A -> BatchSame(A, P, SingletonObj(A, a))) ->
    &a: A -> SameObjSet(A, P, SingletonObj(A, a)):
  match res:
    case (+a, bsame):
      (a, batch_same_to_single(A, P, SingletonObj(A, a), bsame))

# [proof->req~clafer-constraint-semantic-laws~1]
def has_card_one_to_singleton(-A: Data, -P: A -> Type,
    h1: HasCard(A, P, 1n)) -> &a: A -> SameObjSet(A, P, SingletonObj(A, a)):
  one_batch_to_single(A, P, has_card_one_to_batch_same(A, P, h1))

# [proof->req~clafer-constraint-semantic-laws~1]
def has_card_pos_to_nonempty(-A: Data, -P: A -> Type, +p: Nat,
    hp: HasCard(A, P, 1n+p)) -> &a: A -> P(a):
  match hp:
    case (Finite.Cell{+hd, tl}, (bs, (inj, cover))):
      (hd, has_card_sound_at(A, P, 1n+p, Finite.Cell{hd, tl}, bs, Index.ZeroIndex{}))

# [proof->req~clafer-constraint-semantic-laws~1]
def has_card_nonempty_to_pos(-A: Data, -P: A -> Type, +n: Nat,
    hn: HasCard(A, P, n), ne: &a: A -> P(a)) -> Order.LE(1n, n):
  match n:
    case 0n:
      match ne:
        case (+a, pa): has_card_zero_to_empty(A, P, hn, a, pa)
    case 1n+p: Unit{}

# Extensional transport of cardinality along BatchSame.
# [proof->req~clafer-constraint-semantic-laws~1]
def has_card_congr(-A: Data, -P: A -> Type, -Q: A -> Type, +n: Nat,
    pq: BatchSame(A, P, Q), hp: HasCard(A, P, n)) -> HasCard(A, Q, n):
  match pq:
    case (forth, back):
      match hp:
        case (+vec, (bs, (inj, cover))):
          (vec,
           (k => idxs => forth(k, vec_select(A, n, vec, k, idxs), bs(k, idxs)),
            (inj,
             k => xs => qs => cover(k, xs, back(k, xs, qs)))))

# [proof->req~clafer-constraint-semantic-laws~1]
def not_finite_congr(-A: Data, -P: A -> Type, -Q: A -> Type,
    pq: BatchSame(A, P, Q), nf: NotFinite(A, P)) -> NotFinite(A, Q):
  n => hq => nf(n, has_card_congr(A, Q, P, n, batch_same_sym(A, P, Q, pq), hq))

# [proof->req~clafer-constraint-semantic-laws~1]
def card_result_congr(-A: Data, -P: A -> Type, -Q: A -> Type,
    pq: BatchSame(A, P, Q), +res: Maybe<&2, Z.Integer>,
    cr: CardResult(A, P, res)) -> CardResult(A, Q, res):
  match res:
    case None{}: not_finite_congr(A, P, Q, pq, cr)
    case Some{z}:
      match z:
        case Z.Nonnegative{n}: has_card_congr(A, P, Q, n, pq, cr)
        case Z.Negative{k}: cr

# ============================================================================
# 5. Finite subset filtering (DecidableOn, DecidablePred, filter_has_card)
# ============================================================================

# [impl->req~clafer-constraint-denotation~1]
def DecidableOn(-A: Data, -P: A -> Type, +n: Nat, +vec: Finite.Vec(A, n)) -> Type:
  &pred: Finite.Vec(Bool, n) ->
    ((@+k: Nat -> @+idxs: Finite.Vec(Index.At(n), k) ->
        VecAll(A, P, k, vec_select(A, n, vec, k, idxs)) ->
        AllTrue(n, pred, k, idxs)) &
     (@+k: Nat -> @+idxs: Finite.Vec(Index.At(n), k) ->
        AllTrue(n, pred, k, idxs) ->
        VecAll(A, P, k, vec_select(A, n, vec, k, idxs))))

def DecidablePred(-A: Data, -P: A -> Type) -> Type:
  @+n: Nat -> @+vec: Finite.Vec(A, n) -> DecidableOn(A, P, n, vec)

def SubsetFinite(-A: Data, -Ambient: A -> Type, -P: A -> Type) -> Type:
  &n: Nat ->
    (&vec: Finite.Vec(A, n) ->
      (HasCardAt(A, Ambient, n, vec) &
       (BatchSubsetRetain(A, P, Ambient) & DecidableOn(A, P, n, vec))))

def count_true(+n: Nat, pred: Finite.Vec(Bool, n)) -> Nat:
  match n:
    case 0n: 0n
    case 1n+p:
      match pred:
        case Finite.Cell{b, rest}:
          match b:
            case True{}: 1n+count_true(p, rest)
            case False{}: count_true(p, rest)

def filter_indices(+n: Nat, pred: Finite.Vec(Bool, n)) ->
    Finite.Vec(Index.At(n), count_true(n, pred)):
  match n:
    case 0n: Unit{}
    case 1n+p:
      match pred:
        case Finite.Cell{b, rest}:
          match b:
            case True{}:
              Finite.Cell{Index.ZeroIndex{},
                FiniteEmbedding.next_all(p, count_true(p, rest), filter_indices(p, rest))}
            case False{}:
              FiniteEmbedding.next_all(p, count_true(p, rest), filter_indices(p, rest))

def filter_vec(-A: Data, +n: Nat, +vec: Finite.Vec(A, n), +pred: Finite.Vec(Bool, n)) ->
    Finite.Vec(A, count_true(n, pred)):
  vec_select(A, n, vec, count_true(n, pred), filter_indices(n, pred))

def all_true_next_all(+p: Nat, +b: Bool, +rest: Finite.Vec(Bool, p),
    +k: Nat, +idxs: Finite.Vec(Index.At(p), k), at: AllTrue(p, rest, k, idxs)) ->
    AllTrue(1n+p, Finite.Cell{b, rest}, k, FiniteEmbedding.next_all(p, k, idxs)):
  match k:
    case 0n: Unit{}
    case 1n+q:
      match idxs:
        case Finite.Cell{i, it}:
          match at:
            case Finite.Cell{hd, tl}:
              Finite.Cell{hd, all_true_next_all(p, b, rest, q, it, tl)}

def filter_indices_true(+n: Nat, +pred: Finite.Vec(Bool, n)) ->
    AllTrue(n, pred, count_true(n, pred), filter_indices(n, pred)):
  match n:
    case 0n: Unit{}
    case 1n+p:
      match pred:
        case Finite.Cell{b, rest}:
          match b:
            case True{}:
              Finite.Cell{{==},
                all_true_next_all(p, True{}, rest, count_true(p, rest),
                  filter_indices(p, rest), filter_indices_true(p, rest))}
            case False{}:
              all_true_next_all(p, False{}, rest, count_true(p, rest),
                filter_indices(p, rest), filter_indices_true(p, rest))

def next_all_eq_inner(+p: Nat, +k: Nat, +idxs: Finite.Vec(Index.At(p), k),
    +r1: Index.At(k), +r2: Index.At(k),
    same: {Finite.get(Index.At(1n+p), k, FiniteEmbedding.next_all(p, k, idxs), r1) ==
           Finite.get(Index.At(1n+p), k, FiniteEmbedding.next_all(p, k, idxs), r2) : Index.At(1n+p)}) ->
    {Finite.get(Index.At(p), k, idxs, r1) == Finite.get(Index.At(p), k, idxs, r2) : Index.At(p)}:
  Finite.next_injective(p, Finite.get(Index.At(p), k, idxs, r1), Finite.get(Index.At(p), k, idxs, r2),
    Equal.trans(Index.At(1n+p),
      Index.next(p, Finite.get(Index.At(p), k, idxs, r1)),
      Finite.get(Index.At(1n+p), k, FiniteEmbedding.next_all(p, k, idxs), r1),
      Index.next(p, Finite.get(Index.At(p), k, idxs, r2)),
      Equal.sym(Index.At(1n+p),
        Finite.get(Index.At(1n+p), k, FiniteEmbedding.next_all(p, k, idxs), r1),
        Index.next(p, Finite.get(Index.At(p), k, idxs, r1)),
        FiniteEmbedding.get_next_all(p, k, idxs, r1)),
      Equal.trans(Index.At(1n+p),
        Finite.get(Index.At(1n+p), k, FiniteEmbedding.next_all(p, k, idxs), r1),
        Finite.get(Index.At(1n+p), k, FiniteEmbedding.next_all(p, k, idxs), r2),
        Index.next(p, Finite.get(Index.At(p), k, idxs, r2)),
        same,
        FiniteEmbedding.get_next_all(p, k, idxs, r2))))

def filter_indices_inj(+n: Nat, +pred: Finite.Vec(Bool, n),
    +r1: Index.At(count_true(n, pred)), +r2: Index.At(count_true(n, pred)),
    same: {Finite.get(Index.At(n), count_true(n, pred), filter_indices(n, pred), r1) ==
           Finite.get(Index.At(n), count_true(n, pred), filter_indices(n, pred), r2) : Index.At(n)}) ->
    {r1 == r2 : Index.At(count_true(n, pred))}:
  match n:
    case 0n: Index.absurd({r1 == r2 : Index.At(0n)}, r1)
    case 1n+p:
      match pred:
        case Finite.Cell{b, rest}:
          match b:
            case False{}:
              filter_indices_inj(p, rest, r1, r2,
                next_all_eq_inner(p, count_true(p, rest), filter_indices(p, rest), r1, r2, same))
            case True{}:
              match r1 r2:
                case Index.ZeroIndex{} Index.ZeroIndex{}: {==}
                case Index.ZeroIndex{} Index.NextIndex{j2}:
                  Index.absurd(
                    {Index.ZeroIndex{} == Index.NextIndex{j2} : Index.At(1n+count_true(p, rest))},
                    Finite.zero_next(p, Finite.get(Index.At(p), count_true(p, rest), filter_indices(p, rest), j2),
                      Equal.trans(Index.At(1n+p), Index.ZeroIndex{},
                        Finite.get(Index.At(1n+p), count_true(p, rest),
                          FiniteEmbedding.next_all(p, count_true(p, rest), filter_indices(p, rest)), j2),
                        Index.next(p, Finite.get(Index.At(p), count_true(p, rest), filter_indices(p, rest), j2)),
                        same,
                        FiniteEmbedding.get_next_all(p, count_true(p, rest), filter_indices(p, rest), j2))))
                case Index.NextIndex{j1} Index.ZeroIndex{}:
                  Index.absurd(
                    {Index.NextIndex{j1} == Index.ZeroIndex{} : Index.At(1n+count_true(p, rest))},
                    Finite.zero_next(p, Finite.get(Index.At(p), count_true(p, rest), filter_indices(p, rest), j1),
                      Equal.trans(Index.At(1n+p), Index.ZeroIndex{},
                        Finite.get(Index.At(1n+p), count_true(p, rest),
                          FiniteEmbedding.next_all(p, count_true(p, rest), filter_indices(p, rest)), j1),
                        Index.next(p, Finite.get(Index.At(p), count_true(p, rest), filter_indices(p, rest), j1)),
                        Equal.sym(Index.At(1n+p),
                          Finite.get(Index.At(1n+p), count_true(p, rest),
                            FiniteEmbedding.next_all(p, count_true(p, rest), filter_indices(p, rest)), j1),
                          Index.ZeroIndex{}, same),
                        FiniteEmbedding.get_next_all(p, count_true(p, rest), filter_indices(p, rest), j1))))
                case Index.NextIndex{j1} Index.NextIndex{j2}:
                  Equal.cong(Index.At(count_true(p, rest)), Index.At(1n+count_true(p, rest)),
                    Index.next(count_true(p, rest)), j1, j2,
                    filter_indices_inj(p, rest, j1, j2,
                      next_all_eq_inner(p, count_true(p, rest), filter_indices(p, rest), j1, j2, same)))

def lift_hit_next_true(+p: Nat, +rest: Finite.Vec(Bool, p), +j: Index.At(p),
    h: HitIndex<Index.At(p), count_true(p, rest), filter_indices(p, rest), j>) ->
    HitIndex<Index.At(1n+p), 1n+count_true(p, rest),
      Finite.Cell{Index.ZeroIndex{}, FiniteEmbedding.next_all(p, count_true(p, rest), filter_indices(p, rest))},
      Index.NextIndex{j}>:
  match h:
    case HitIndex{r, eq}:
      HitIndex{Index.NextIndex{r},
        Equal.trans(Index.At(1n+p),
          Finite.get(Index.At(1n+p), count_true(p, rest),
            FiniteEmbedding.next_all(p, count_true(p, rest), filter_indices(p, rest)), r),
          Index.next(p, Finite.get(Index.At(p), count_true(p, rest), filter_indices(p, rest), r)),
          Index.next(p, j),
          FiniteEmbedding.get_next_all(p, count_true(p, rest), filter_indices(p, rest), r),
          Equal.cong(Index.At(p), Index.At(1n+p), Index.next(p),
            Finite.get(Index.At(p), count_true(p, rest), filter_indices(p, rest), r), j, eq))}

def lift_hit_next_false(+p: Nat, +rest: Finite.Vec(Bool, p), +j: Index.At(p),
    h: HitIndex<Index.At(p), count_true(p, rest), filter_indices(p, rest), j>) ->
    HitIndex<Index.At(1n+p), count_true(p, rest),
      FiniteEmbedding.next_all(p, count_true(p, rest), filter_indices(p, rest)),
      Index.NextIndex{j}>:
  match h:
    case HitIndex{r, eq}:
      HitIndex{r,
        Equal.trans(Index.At(1n+p),
          Finite.get(Index.At(1n+p), count_true(p, rest),
            FiniteEmbedding.next_all(p, count_true(p, rest), filter_indices(p, rest)), r),
          Index.next(p, Finite.get(Index.At(p), count_true(p, rest), filter_indices(p, rest), r)),
          Index.next(p, j),
          FiniteEmbedding.get_next_all(p, count_true(p, rest), filter_indices(p, rest), r),
          Equal.cong(Index.At(p), Index.At(1n+p), Index.next(p),
            Finite.get(Index.At(p), count_true(p, rest), filter_indices(p, rest), r), j, eq))}

def filter_indices_find(+n: Nat, +pred: Finite.Vec(Bool, n), +i: Index.At(n),
    ht: {Finite.get(Bool, n, pred, i) == True{} : Bool}) ->
    HitIndex<Index.At(n), count_true(n, pred), filter_indices(n, pred), i>:
  match n:
    case 0n:
      Index.absurd(HitIndex<Index.At(0n), 0n, Unit{}, i>, i)
    case 1n+p:
      match pred:
        case Finite.Cell{b, rest}:
          match b:
            case True{}:
              match i:
                case Index.ZeroIndex{}: HitIndex{Index.ZeroIndex{}, {==}}
                case Index.NextIndex{j}:
                  lift_hit_next_true(p, rest, j, filter_indices_find(p, rest, j, ht))
            case False{}:
              match i:
                case Index.ZeroIndex{}:
                  Index.absurd(
                    HitIndex<Index.At(1n+p), count_true(p, rest),
                      FiniteEmbedding.next_all(p, count_true(p, rest), filter_indices(p, rest)),
                      Index.ZeroIndex{}>,
                    Logic.false_true(ht))
                case Index.NextIndex{j}:
                  lift_hit_next_false(p, rest, j, filter_indices_find(p, rest, j, ht))

def filter_hit_one_of(-A: Data, +n: Nat, +vec: Finite.Vec(A, n), +pred: Finite.Vec(Bool, n),
    +x: A, +i: Index.At(n), +eq_x: {Finite.get(A, n, vec, i) == x : A},
    found: HitIndex<Index.At(n), count_true(n, pred), filter_indices(n, pred), i>) ->
    HitIndex<A, count_true(n, pred), filter_vec(A, n, vec, pred), x>:
  match found:
    case HitIndex{r, eq_r}:
      HitIndex{r,
        Equal.trans(A,
          Finite.get(A, count_true(n, pred), filter_vec(A, n, vec, pred), r),
          Finite.get(A, n, vec, Finite.get(Index.At(n), count_true(n, pred), filter_indices(n, pred), r)),
          x,
          get_vec_select(A, n, vec, count_true(n, pred), filter_indices(n, pred), r),
          Equal.trans(A,
            Finite.get(A, n, vec, Finite.get(Index.At(n), count_true(n, pred), filter_indices(n, pred), r)),
            Finite.get(A, n, vec, i),
            x,
            Equal.cong(Index.At(n), A, idx => Finite.get(A, n, vec, idx),
              Finite.get(Index.At(n), count_true(n, pred), filter_indices(n, pred), r), i, eq_r),
            eq_x))}

def filter_hit_one(-A: Data, +n: Nat, +vec: Finite.Vec(A, n), +pred: Finite.Vec(Bool, n),
    +x: A, +i: Index.At(n), +eq_x: {Finite.get(A, n, vec, i) == x : A},
    ht: {Finite.get(Bool, n, pred, i) == True{} : Bool}) ->
    HitIndex<A, count_true(n, pred), filter_vec(A, n, vec, pred), x>:
  filter_hit_one_of(A, n, vec, pred, x, i, eq_x, filter_indices_find(n, pred, i, ht))

def filter_hits_from_true(-A: Data, +n: Nat, +vec: Finite.Vec(A, n), +pred: Finite.Vec(Bool, n),
    +m: Nat, +xs: Finite.Vec(A, m), +hits: VecHits(A, n, vec, m, xs),
    trues: AllTrue(n, pred, m, hits_indices(A, n, vec, m, xs, hits))) ->
    VecHits(A, count_true(n, pred), filter_vec(A, n, vec, pred), m, xs):
  match m:
    case 0n: Unit{}
    case 1n+p:
      match xs:
        case Finite.Cell{x, xt}:
          match hits:
            case Finite.Cell{HitIndex{i, eq_x}, hrest}:
              match trues:
                case Finite.Cell{ht, trest}:
                  Finite.Cell{
                    filter_hit_one(A, n, vec, pred, x, i, eq_x, ht),
                    filter_hits_from_true(A, n, vec, pred, p, xt, hrest, trest)}

def filter_vec_inj(-A: Data, +n: Nat, +vec: Finite.Vec(A, n), +pred: Finite.Vec(Bool, n),
    inj_amb: VecInjective(A, n, vec)) ->
    VecInjective(A, count_true(n, pred), filter_vec(A, n, vec, pred)):
  +k: Nat = count_true(n, pred)
  +fi: Finite.Vec(Index.At(n), k) = filter_indices(n, pred)
  r1 => r2 => same =>
    filter_indices_inj(n, pred, r1, r2,
      inj_amb(Finite.get(Index.At(n), k, fi, r1), Finite.get(Index.At(n), k, fi, r2),
        Equal.trans(A,
          Finite.get(A, n, vec, Finite.get(Index.At(n), k, fi, r1)),
          Finite.get(A, k, filter_vec(A, n, vec, pred), r1),
          Finite.get(A, n, vec, Finite.get(Index.At(n), k, fi, r2)),
          Equal.sym(A,
            Finite.get(A, k, filter_vec(A, n, vec, pred), r1),
            Finite.get(A, n, vec, Finite.get(Index.At(n), k, fi, r1)),
            get_vec_select(A, n, vec, k, fi, r1)),
          Equal.trans(A,
            Finite.get(A, k, filter_vec(A, n, vec, pred), r1),
            Finite.get(A, k, filter_vec(A, n, vec, pred), r2),
            Finite.get(A, n, vec, Finite.get(Index.At(n), k, fi, r2)),
            same,
            get_vec_select(A, n, vec, k, fi, r2)))))

def filter_batch_sound(-A: Data, -P: A -> Type, +n: Nat, +vec: Finite.Vec(A, n),
    +pred: Finite.Vec(Bool, n),
    from_true: @+k: Nat -> @+idxs: Finite.Vec(Index.At(n), k) ->
      AllTrue(n, pred, k, idxs) -> VecAll(A, P, k, vec_select(A, n, vec, k, idxs))) ->
    BatchSound(A, P, count_true(n, pred), filter_vec(A, n, vec, pred)):
  +k: Nat = count_true(n, pred)
  +fi: Finite.Vec(Index.At(n), k) = filter_indices(n, pred)
  +fi_true: AllTrue(n, pred, k, fi) = filter_indices_true(n, pred)
  m => rs =>
    vec_all_transport(A, P, m,
      vec_select(A, n, vec, m, vec_select(Index.At(n), k, fi, m, rs)),
      vec_select(A, k, filter_vec(A, n, vec, pred), m, rs),
      Equal.sym(Finite.Vec(A, m),
        vec_select(A, k, filter_vec(A, n, vec, pred), m, rs),
        vec_select(A, n, vec, m, vec_select(Index.At(n), k, fi, m, rs)),
        vec_select_compose(A, n, vec, k, fi, m, rs)),
      from_true(m, vec_select(Index.At(n), k, fi, m, rs),
        all_true_select(n, pred, k, fi, fi_true, m, rs)))

def filter_batch_cover_step(-A: Data, -P: A -> Type, +n: Nat, +vec: Finite.Vec(A, n),
    +pred: Finite.Vec(Bool, n),
    to_true: @+m: Nat -> @+idxs: Finite.Vec(Index.At(n), m) ->
      VecAll(A, P, m, vec_select(A, n, vec, m, idxs)) -> AllTrue(n, pred, m, idxs),
    +m: Nat, +xs: Finite.Vec(A, m), +hits: VecHits(A, n, vec, m, xs),
    ps: VecAll(A, P, m, xs)) ->
    VecHits(A, count_true(n, pred), filter_vec(A, n, vec, pred), m, xs):
  +idxs: Finite.Vec(Index.At(n), m) = hits_indices(A, n, vec, m, xs, hits)
  trues: AllTrue(n, pred, m, idxs) = to_true(m, idxs,
    vec_all_transport(A, P, m, xs, vec_select(A, n, vec, m, idxs),
      Equal.sym(Finite.Vec(A, m), vec_select(A, n, vec, m, idxs), xs,
        hits_select_eq(A, n, vec, m, xs, hits)),
      ps))
  filter_hits_from_true(A, n, vec, pred, m, xs, hits, trues)

def filter_batch_cover_pair(-A: Data, -Ambient: A -> Type, -P: A -> Type,
    +n: Nat, +vec: Finite.Vec(A, n), +pred: Finite.Vec(Bool, n),
    cover_amb: BatchCover(A, Ambient, n, vec),
    to_true: @+m: Nat -> @+idxs: Finite.Vec(Index.At(n), m) ->
      VecAll(A, P, m, vec_select(A, n, vec, m, idxs)) -> AllTrue(n, pred, m, idxs),
    +m: Nat, +xs: Finite.Vec(A, m),
    pair: VecAll(A, Ambient, m, xs) & VecAll(A, P, m, xs)) ->
    VecHits(A, count_true(n, pred), filter_vec(A, n, vec, pred), m, xs):
  match pair:
    case (ambs, ps2):
      filter_batch_cover_step(A, P, n, vec, pred, to_true, m, xs, cover_amb(m, xs, ambs), ps2)

def filter_batch_cover(-A: Data, -Ambient: A -> Type, -P: A -> Type,
    +n: Nat, +vec: Finite.Vec(A, n), +pred: Finite.Vec(Bool, n),
    cover_amb: BatchCover(A, Ambient, n, vec),
    sub_retain: BatchSubsetRetain(A, P, Ambient),
    to_true: @+m: Nat -> @+idxs: Finite.Vec(Index.At(n), m) ->
      VecAll(A, P, m, vec_select(A, n, vec, m, idxs)) -> AllTrue(n, pred, m, idxs)) ->
    BatchCover(A, P, count_true(n, pred), filter_vec(A, n, vec, pred)):
  m => xs => ps =>
    filter_batch_cover_pair(A, Ambient, P, n, vec, pred, cover_amb, to_true, m, xs, sub_retain(m, xs, ps))

# [proof->req~clafer-constraint-semantic-laws~1]
def filter_has_card_at(-A: Data, -Ambient: A -> Type, -P: A -> Type,
    +n: Nat, +vec: Finite.Vec(A, n),
    amb_at: HasCardAt(A, Ambient, n, vec),
    sub_retain: BatchSubsetRetain(A, P, Ambient),
    dec: DecidableOn(A, P, n, vec)) -> &k: Nat -> HasCard(A, P, k):
  match amb_at:
    case (bs_amb, (inj_amb, cover_amb)):
      match dec:
        case (+pred, (to_true, from_true)):
          (count_true(n, pred),
           (filter_vec(A, n, vec, pred),
            (filter_batch_sound(A, P, n, vec, pred, from_true),
             (filter_vec_inj(A, n, vec, pred, inj_amb),
              filter_batch_cover(A, Ambient, P, n, vec, pred, cover_amb, sub_retain, to_true)))))

# [proof->req~clafer-constraint-semantic-laws~1]
def filter_has_card(-A: Data, -Ambient: A -> Type, -P: A -> Type,
    sf: SubsetFinite(A, Ambient, P)) -> &k: Nat -> HasCard(A, P, k):
  match sf:
    case (+n, (+vec, (amb_at, (sub_retain, dec)))):
      filter_has_card_at(A, Ambient, P, n, vec, amb_at, sub_retain, dec)

# [proof->req~clafer-constraint-semantic-laws~1]
def filter_has_card_of_pred(-A: Data, -Ambient: A -> Type, -P: A -> Type, +n: Nat,
    amb: HasCard(A, Ambient, n),
    sub_retain: BatchSubsetRetain(A, P, Ambient),
    dp: DecidablePred(A, P)) -> &k: Nat -> HasCard(A, P, k):
  match amb:
    case (+vec, amb_at):
      filter_has_card_at(A, Ambient, P, n, vec, amb_at, sub_retain, dp(n, vec))

# ============================================================================
# 6. Cartesian product cardinality (prod_has_card, pair_has_card)
# ============================================================================

def vec_append(-A: Data, +a: Nat, +b: Nat,
    xs: Finite.Vec(A, a), ys: Finite.Vec(A, b)) -> Finite.Vec(A, Nat.add(a, b)):
  match a:
    case 0n: ys
    case 1n+p:
      match xs:
        case Finite.Cell{hd, tl}:
          Finite.Cell{hd, vec_append(A, p, b, tl, ys)}

def vec_pair_row(-A: Data, -B: Data, +x: A, +n: Nat, ys: Finite.Vec(B, n)) ->
    Finite.Vec(Pair.LinkPair<A, B>, n):
  match n:
    case 0n: Unit{}
    case 1n+q:
      match ys:
        case Finite.Cell{y, yt}:
          Finite.Cell{Pair.LinkPair{x, y}, vec_pair_row(A, B, x, q, yt)}

def vec_prod(-A: Data, -B: Data, +m: Nat, +n: Nat,
    xs: Finite.Vec(A, m), +ys: Finite.Vec(B, n)) ->
    Finite.Vec(Pair.LinkPair<A, B>, Nat.mul(m, n)):
  match m:
    case 0n: Unit{}
    case 1n+p:
      match xs:
        case Finite.Cell{x, xt}:
          vec_append(Pair.LinkPair<A, B>, n, Nat.mul(p, n),
            vec_pair_row(A, B, x, n, ys),
            vec_prod(A, B, p, n, xt, ys))

def idx_inl(+a: Nat, +b: Nat, i: Index.At(a)) -> Index.At(Nat.add(a, b)):
  match a:
    case 0n: Index.absurd(Index.At(b), i)
    case 1n+p:
      match i:
        case Index.ZeroIndex{}: Index.ZeroIndex{}
        case Index.NextIndex{j}: Index.NextIndex{idx_inl(p, b, j)}

def idx_inr(+a: Nat, +b: Nat, j: Index.At(b)) -> Index.At(Nat.add(a, b)):
  match a:
    case 0n: j
    case 1n+p: Index.NextIndex{idx_inr(p, b, j)}

def idx_split_step(+p: Nat, +b: Nat, e: Either<&2, &2, Index.At(p), Index.At(b)>) ->
    Either<&2, &2, Index.At(1n+p), Index.At(b)>:
  match e:
    case Inl{i}: Inl{Index.NextIndex{i}}
    case Inr{j}: Inr{j}

def idx_split(+a: Nat, +b: Nat, k: Index.At(Nat.add(a, b))) ->
    Either<&2, &2, Index.At(a), Index.At(b)>:
  match a:
    case 0n: Inr{k}
    case 1n+p:
      match k:
        case Index.ZeroIndex{}: Inl{Index.ZeroIndex{}}
        case Index.NextIndex{k2}: idx_split_step(p, b, idx_split(p, b, k2))

def idx_unsplit(+a: Nat, +b: Nat, e: Either<&2, &2, Index.At(a), Index.At(b)>) ->
    Index.At(Nat.add(a, b)):
  match e:
    case Inl{i}: idx_inl(a, b, i)
    case Inr{j}: idx_inr(a, b, j)

def idx_unsplit_step_eq(+p: Nat, +b: Nat, +e: Either<&2, &2, Index.At(p), Index.At(b)>) ->
    {idx_unsplit(1n+p, b, idx_split_step(p, b, e)) ==
     Index.next(Nat.add(p, b), idx_unsplit(p, b, e)) : Index.At(1n+Nat.add(p, b))}:
  match e:
    case Inl{i}: {==}
    case Inr{j}: {==}

def idx_unsplit_split(+a: Nat, +b: Nat, +k: Index.At(Nat.add(a, b))) ->
    {idx_unsplit(a, b, idx_split(a, b, k)) == k : Index.At(Nat.add(a, b))}:
  match a:
    case 0n: {==}
    case 1n+p:
      match k:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{k2}:
          Equal.trans(Index.At(1n+Nat.add(p, b)),
            idx_unsplit(1n+p, b, idx_split_step(p, b, idx_split(p, b, k2))),
            Index.next(Nat.add(p, b), idx_unsplit(p, b, idx_split(p, b, k2))),
            Index.next(Nat.add(p, b), k2),
            idx_unsplit_step_eq(p, b, idx_split(p, b, k2)),
            Equal.cong(Index.At(Nat.add(p, b)), Index.At(1n+Nat.add(p, b)),
              Index.next(Nat.add(p, b)),
              idx_unsplit(p, b, idx_split(p, b, k2)), k2,
              idx_unsplit_split(p, b, k2)))

def get_append_inl(-A: Data, +a: Nat, +b: Nat,
    +xs: Finite.Vec(A, a), +ys: Finite.Vec(A, b), +i: Index.At(a)) ->
    {Finite.get(A, Nat.add(a, b), vec_append(A, a, b, xs, ys), idx_inl(a, b, i)) ==
     Finite.get(A, a, xs, i) : A}:
  match a:
    case 0n:
      Index.absurd(
        {Finite.get(A, b, vec_append(A, 0n, b, xs, ys), idx_inl(0n, b, i)) == Finite.get(A, 0n, xs, i) : A}, i)
    case 1n+p:
      match xs:
        case Finite.Cell{hd, tl}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{j}: get_append_inl(A, p, b, tl, ys, j)

def get_append_inr(-A: Data, +a: Nat, +b: Nat,
    +xs: Finite.Vec(A, a), +ys: Finite.Vec(A, b), +j: Index.At(b)) ->
    {Finite.get(A, Nat.add(a, b), vec_append(A, a, b, xs, ys), idx_inr(a, b, j)) ==
     Finite.get(A, b, ys, j) : A}:
  match a:
    case 0n: {==}
    case 1n+p:
      match xs:
        case Finite.Cell{hd, tl}:
          get_append_inr(A, p, b, tl, ys, j)

def get_pair_row(-A: Data, -B: Data, +x: A, +n: Nat, +ys: Finite.Vec(B, n), +j: Index.At(n)) ->
    {Finite.get(Pair.LinkPair<A, B>, n, vec_pair_row(A, B, x, n, ys), j) ==
     Pair.LinkPair{x, Finite.get(B, n, ys, j)} : Pair.LinkPair<A, B>}:
  match n:
    case 0n:
      Index.absurd(
        {Finite.get(Pair.LinkPair<A, B>, 0n, vec_pair_row(A, B, x, 0n, ys), j) ==
         Pair.LinkPair{x, Finite.get(B, 0n, ys, j)} : Pair.LinkPair<A, B>}, j)
    case 1n+q:
      match ys:
        case Finite.Cell{y, yt}:
          match j:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{j2}: get_pair_row(A, B, x, q, yt, j2)

def prod_idx_pack(+m: Nat, +n: Nat, i: Index.At(m), j: Index.At(n)) ->
    Index.At(Nat.mul(m, n)):
  match m:
    case 0n: Index.absurd(Index.At(0n), i)
    case 1n+p:
      match i:
        case Index.ZeroIndex{}: idx_inl(n, Nat.mul(p, n), j)
        case Index.NextIndex{i2}: idx_inr(n, Nat.mul(p, n), prod_idx_pack(p, n, i2, j))

def prod_idx_unpack_step(+p: Nat, +n: Nat, pair: Pair.LinkPair<Index.At(p), Index.At(n)>) ->
    Pair.LinkPair<Index.At(1n+p), Index.At(n)>:
  match pair:
    case Pair.LinkPair{i2, j}: Pair.LinkPair{Index.NextIndex{i2}, j}

def prod_idx_unpack_of(+p: Nat, +n: Nat, e: Either<&2, &2, Index.At(n), Index.At(Nat.mul(p, n))>,
    rec: Index.At(Nat.mul(p, n)) -> Pair.LinkPair<Index.At(p), Index.At(n)>) ->
    Pair.LinkPair<Index.At(1n+p), Index.At(n)>:
  match e:
    case Inl{j}: Pair.LinkPair{Index.ZeroIndex{}, j}
    case Inr{k2}: prod_idx_unpack_step(p, n, rec(k2))

def prod_idx_unpack(+m: Nat, +n: Nat, k: Index.At(Nat.mul(m, n))) ->
    Pair.LinkPair<Index.At(m), Index.At(n)>:
  match m:
    case 0n: Index.absurd(Pair.LinkPair<Index.At(0n), Index.At(n)>, k)
    case 1n+p:
      prod_idx_unpack_of(p, n, idx_split(n, Nat.mul(p, n), k), k2 => prod_idx_unpack(p, n, k2))

def prod_pack_pair(+m: Nat, +n: Nat, pair: Pair.LinkPair<Index.At(m), Index.At(n)>) ->
    Index.At(Nat.mul(m, n)):
  match pair:
    case Pair.LinkPair{i, j}: prod_idx_pack(m, n, i, j)

def prod_pack_unpack_step(+p: Nat, +n: Nat,
    +pair: Pair.LinkPair<Index.At(p), Index.At(n)>) ->
    {prod_pack_pair(1n+p, n, prod_idx_unpack_step(p, n, pair)) ==
     idx_inr(n, Nat.mul(p, n), prod_pack_pair(p, n, pair)) : Index.At(Nat.add(n, Nat.mul(p, n)))}:
  match pair:
    case Pair.LinkPair{i2, j}: {==}

def prod_pack_unpack_of(+p: Nat, +n: Nat,
    +e: Either<&2, &2, Index.At(n), Index.At(Nat.mul(p, n))>,
    ih: @+k2: Index.At(Nat.mul(p, n)) ->
      {prod_pack_pair(p, n, prod_idx_unpack(p, n, k2)) == k2 : Index.At(Nat.mul(p, n))}) ->
    {prod_pack_pair(1n+p, n, prod_idx_unpack_of(p, n, e, k2 => prod_idx_unpack(p, n, k2))) ==
     idx_unsplit(n, Nat.mul(p, n), e) : Index.At(Nat.add(n, Nat.mul(p, n)))}:
  match e:
    case Inl{j}: {==}
    case Inr{k2}:
      Equal.trans(Index.At(Nat.add(n, Nat.mul(p, n))),
        prod_pack_pair(1n+p, n, prod_idx_unpack_step(p, n, prod_idx_unpack(p, n, k2))),
        idx_inr(n, Nat.mul(p, n), prod_pack_pair(p, n, prod_idx_unpack(p, n, k2))),
        idx_inr(n, Nat.mul(p, n), k2),
        prod_pack_unpack_step(p, n, prod_idx_unpack(p, n, k2)),
        Equal.cong(Index.At(Nat.mul(p, n)), Index.At(Nat.add(n, Nat.mul(p, n))),
          idx_inr(n, Nat.mul(p, n)),
          prod_pack_pair(p, n, prod_idx_unpack(p, n, k2)), k2,
          ih(k2)))

def prod_idx_pack_unpack(+m: Nat, +n: Nat, +k: Index.At(Nat.mul(m, n))) ->
    {prod_pack_pair(m, n, prod_idx_unpack(m, n, k)) == k : Index.At(Nat.mul(m, n))}:
  match m:
    case 0n: Index.absurd({prod_pack_pair(0n, n, prod_idx_unpack(0n, n, k)) == k : Index.At(0n)}, k)
    case 1n+p:
      Equal.trans(Index.At(Nat.add(n, Nat.mul(p, n))),
        prod_pack_pair(1n+p, n, prod_idx_unpack(1n+p, n, k)),
        idx_unsplit(n, Nat.mul(p, n), idx_split(n, Nat.mul(p, n), k)),
        k,
        prod_pack_unpack_of(p, n, idx_split(n, Nat.mul(p, n), k),
          k2 => prod_idx_pack_unpack(p, n, k2)),
        idx_unsplit_split(n, Nat.mul(p, n), k))

def get_vec_prod_pack(-A: Data, -B: Data, +m: Nat, +n: Nat,
    +vm: Finite.Vec(A, m), +vn: Finite.Vec(B, n),
    +i: Index.At(m), +j: Index.At(n)) ->
    {Finite.get(Pair.LinkPair<A, B>, Nat.mul(m, n), vec_prod(A, B, m, n, vm, vn), prod_idx_pack(m, n, i, j)) ==
     Pair.LinkPair{Finite.get(A, m, vm, i), Finite.get(B, n, vn, j)} : Pair.LinkPair<A, B>}:
  match m:
    case 0n:
      Index.absurd(
        {Finite.get(Pair.LinkPair<A, B>, 0n, vec_prod(A, B, 0n, n, vm, vn), prod_idx_pack(0n, n, i, j)) ==
         Pair.LinkPair{Finite.get(A, 0n, vm, i), Finite.get(B, n, vn, j)} : Pair.LinkPair<A, B>}, i)
    case 1n+p:
      match vm:
        case Finite.Cell{x, xt}:
          match i:
            case Index.ZeroIndex{}:
              Equal.trans(Pair.LinkPair<A, B>,
                Finite.get(Pair.LinkPair<A, B>, Nat.add(n, Nat.mul(p, n)),
                  vec_append(Pair.LinkPair<A, B>, n, Nat.mul(p, n),
                    vec_pair_row(A, B, x, n, vn), vec_prod(A, B, p, n, xt, vn)),
                  idx_inl(n, Nat.mul(p, n), j)),
                Finite.get(Pair.LinkPair<A, B>, n, vec_pair_row(A, B, x, n, vn), j),
                Pair.LinkPair{x, Finite.get(B, n, vn, j)},
                get_append_inl(Pair.LinkPair<A, B>, n, Nat.mul(p, n),
                  vec_pair_row(A, B, x, n, vn), vec_prod(A, B, p, n, xt, vn), j),
                get_pair_row(A, B, x, n, vn, j))
            case Index.NextIndex{i2}:
              Equal.trans(Pair.LinkPair<A, B>,
                Finite.get(Pair.LinkPair<A, B>, Nat.add(n, Nat.mul(p, n)),
                  vec_append(Pair.LinkPair<A, B>, n, Nat.mul(p, n),
                    vec_pair_row(A, B, x, n, vn), vec_prod(A, B, p, n, xt, vn)),
                  idx_inr(n, Nat.mul(p, n), prod_idx_pack(p, n, i2, j))),
                Finite.get(Pair.LinkPair<A, B>, Nat.mul(p, n),
                  vec_prod(A, B, p, n, xt, vn), prod_idx_pack(p, n, i2, j)),
                Pair.LinkPair{Finite.get(A, p, xt, i2), Finite.get(B, n, vn, j)},
                get_append_inr(Pair.LinkPair<A, B>, n, Nat.mul(p, n),
                  vec_pair_row(A, B, x, n, vn), vec_prod(A, B, p, n, xt, vn),
                  prod_idx_pack(p, n, i2, j)),
                get_vec_prod_pack(A, B, p, n, xt, vn, i2, j))

def get_vec_prod_unpack_pair(-A: Data, -B: Data, +m: Nat, +n: Nat,
    +vm: Finite.Vec(A, m), +vn: Finite.Vec(B, n),
    +pair: Pair.LinkPair<Index.At(m), Index.At(n)>) ->
    {Finite.get(Pair.LinkPair<A, B>, Nat.mul(m, n), vec_prod(A, B, m, n, vm, vn), prod_pack_pair(m, n, pair)) ==
     Pair.LinkPair{
       Finite.get(A, m, vm, Pair.left(Index.At(m), Index.At(n), pair)),
       Finite.get(B, n, vn, Pair.right(Index.At(m), Index.At(n), pair))} : Pair.LinkPair<A, B>}:
  match pair:
    case Pair.LinkPair{i, j}: get_vec_prod_pack(A, B, m, n, vm, vn, i, j)

def get_vec_prod_unpack(-A: Data, -B: Data, +m: Nat, +n: Nat,
    +vm: Finite.Vec(A, m), +vn: Finite.Vec(B, n),
    +k: Index.At(Nat.mul(m, n))) ->
    {Finite.get(Pair.LinkPair<A, B>, Nat.mul(m, n), vec_prod(A, B, m, n, vm, vn), k) ==
     Pair.LinkPair{
       Finite.get(A, m, vm, Pair.left(Index.At(m), Index.At(n), prod_idx_unpack(m, n, k))),
       Finite.get(B, n, vn, Pair.right(Index.At(m), Index.At(n), prod_idx_unpack(m, n, k)))} : Pair.LinkPair<A, B>}:
  Equal.trans(Pair.LinkPair<A, B>,
    Finite.get(Pair.LinkPair<A, B>, Nat.mul(m, n), vec_prod(A, B, m, n, vm, vn), k),
    Finite.get(Pair.LinkPair<A, B>, Nat.mul(m, n), vec_prod(A, B, m, n, vm, vn),
      prod_pack_pair(m, n, prod_idx_unpack(m, n, k))),
    Pair.LinkPair{
      Finite.get(A, m, vm, Pair.left(Index.At(m), Index.At(n), prod_idx_unpack(m, n, k))),
      Finite.get(B, n, vn, Pair.right(Index.At(m), Index.At(n), prod_idx_unpack(m, n, k)))},
    Equal.cong(Index.At(Nat.mul(m, n)), Pair.LinkPair<A, B>,
      idx => Finite.get(Pair.LinkPair<A, B>, Nat.mul(m, n), vec_prod(A, B, m, n, vm, vn), idx),
      k, prod_pack_pair(m, n, prod_idx_unpack(m, n, k)),
      Equal.sym(Index.At(Nat.mul(m, n)),
        prod_pack_pair(m, n, prod_idx_unpack(m, n, k)), k,
        prod_idx_pack_unpack(m, n, k))),
    get_vec_prod_unpack_pair(A, B, m, n, vm, vn, prod_idx_unpack(m, n, k)))

def vec_pair_fst(-A: Data, -B: Data, +k: Nat, ps: Finite.Vec(Pair.LinkPair<A, B>, k)) -> Finite.Vec(A, k):
  match k:
    case 0n: Unit{}
    case 1n+r:
      match ps:
        case Finite.Cell{p, rest}: Finite.Cell{Pair.left(A, B, p), vec_pair_fst(A, B, r, rest)}

def vec_pair_snd(-A: Data, -B: Data, +k: Nat, ps: Finite.Vec(Pair.LinkPair<A, B>, k)) -> Finite.Vec(B, k):
  match k:
    case 0n: Unit{}
    case 1n+r:
      match ps:
        case Finite.Cell{p, rest}: Finite.Cell{Pair.right(A, B, p), vec_pair_snd(A, B, r, rest)}

def vec_unpack_fst(+m: Nat, +n: Nat, +k: Nat, ks: Finite.Vec(Index.At(Nat.mul(m, n)), k)) ->
    Finite.Vec(Index.At(m), k):
  match k:
    case 0n: Unit{}
    case 1n+r:
      match ks:
        case Finite.Cell{idx, rest}:
          Finite.Cell{Pair.left(Index.At(m), Index.At(n), prod_idx_unpack(m, n, idx)),
            vec_unpack_fst(m, n, r, rest)}

def vec_unpack_snd(+m: Nat, +n: Nat, +k: Nat, ks: Finite.Vec(Index.At(Nat.mul(m, n)), k)) ->
    Finite.Vec(Index.At(n), k):
  match k:
    case 0n: Unit{}
    case 1n+r:
      match ks:
        case Finite.Cell{idx, rest}:
          Finite.Cell{Pair.right(Index.At(m), Index.At(n), prod_idx_unpack(m, n, idx)),
            vec_unpack_snd(m, n, r, rest)}

def prod_sound_zip(-A: Data, -B: Data, -P: A -> Type, -Q: B -> Type,
    +m: Nat, +n: Nat, +vm: Finite.Vec(A, m), +vn: Finite.Vec(B, n),
    +k: Nat, +ks: Finite.Vec(Index.At(Nat.mul(m, n)), k),
    all_p: VecAll(A, P, k, vec_select(A, m, vm, k, vec_unpack_fst(m, n, k, ks))),
    all_q: VecAll(B, Q, k, vec_select(B, n, vn, k, vec_unpack_snd(m, n, k, ks)))) ->
    VecAll(Pair.LinkPair<A, B>, ProdPred(A, B, P, Q), k,
      vec_select(Pair.LinkPair<A, B>, Nat.mul(m, n), vec_prod(A, B, m, n, vm, vn), k, ks)):
  match k:
    case 0n: Unit{}
    case 1n+r:
      match ks:
        case Finite.Cell{idx, rest}:
          match all_p:
            case (phd, ptl):
              match all_q:
                case (qhd, qtl):
                  (transport_pred(Pair.LinkPair<A, B>, ProdPred(A, B, P, Q),
                     Pair.LinkPair{
                       Finite.get(A, m, vm, Pair.left(Index.At(m), Index.At(n), prod_idx_unpack(m, n, idx))),
                       Finite.get(B, n, vn, Pair.right(Index.At(m), Index.At(n), prod_idx_unpack(m, n, idx)))},
                     Finite.get(Pair.LinkPair<A, B>, Nat.mul(m, n), vec_prod(A, B, m, n, vm, vn), idx),
                     Equal.sym(Pair.LinkPair<A, B>,
                       Finite.get(Pair.LinkPair<A, B>, Nat.mul(m, n), vec_prod(A, B, m, n, vm, vn), idx),
                       Pair.LinkPair{
                         Finite.get(A, m, vm, Pair.left(Index.At(m), Index.At(n), prod_idx_unpack(m, n, idx))),
                         Finite.get(B, n, vn, Pair.right(Index.At(m), Index.At(n), prod_idx_unpack(m, n, idx)))},
                       get_vec_prod_unpack(A, B, m, n, vm, vn, idx)),
                     (phd, qhd)),
                   prod_sound_zip(A, B, P, Q, m, n, vm, vn, r, rest, ptl, qtl))

def pair_eta(-A: Data, -B: Data, +p: Pair.LinkPair<A, B>) ->
    {p == Pair.LinkPair{Pair.left(A, B, p), Pair.right(A, B, p)} : Pair.LinkPair<A, B>}:
  match p:
    case Pair.LinkPair{a, b}: {==}

def prod_vec_inj(-A: Data, -B: Data, +m: Nat, +n: Nat,
    +vm: Finite.Vec(A, m), +vn: Finite.Vec(B, n),
    inj_m: VecInjective(A, m, vm), inj_n: VecInjective(B, n, vn)) ->
    VecInjective(Pair.LinkPair<A, B>, Nat.mul(m, n), vec_prod(A, B, m, n, vm, vn)):
  k1 => k2 => same =>
    +u1: Pair.LinkPair<Index.At(m), Index.At(n)> = prod_idx_unpack(m, n, k1)
    +u2: Pair.LinkPair<Index.At(m), Index.At(n)> = prod_idx_unpack(m, n, k2)
    +i1: Index.At(m) = Pair.left(Index.At(m), Index.At(n), u1)
    +j1: Index.At(n) = Pair.right(Index.At(m), Index.At(n), u1)
    +i2: Index.At(m) = Pair.left(Index.At(m), Index.At(n), u2)
    +j2: Index.At(n) = Pair.right(Index.At(m), Index.At(n), u2)
    +pair_eq: {Pair.LinkPair{Finite.get(A, m, vm, i1), Finite.get(B, n, vn, j1)} ==
               Pair.LinkPair{Finite.get(A, m, vm, i2), Finite.get(B, n, vn, j2)} : Pair.LinkPair<A, B>} =
      Equal.trans(Pair.LinkPair<A, B>,
        Pair.LinkPair{Finite.get(A, m, vm, i1), Finite.get(B, n, vn, j1)},
        Finite.get(Pair.LinkPair<A, B>, Nat.mul(m, n), vec_prod(A, B, m, n, vm, vn), k1),
        Pair.LinkPair{Finite.get(A, m, vm, i2), Finite.get(B, n, vn, j2)},
        Equal.sym(Pair.LinkPair<A, B>,
          Finite.get(Pair.LinkPair<A, B>, Nat.mul(m, n), vec_prod(A, B, m, n, vm, vn), k1),
          Pair.LinkPair{Finite.get(A, m, vm, i1), Finite.get(B, n, vn, j1)},
          get_vec_prod_unpack(A, B, m, n, vm, vn, k1)),
        Equal.trans(Pair.LinkPair<A, B>,
          Finite.get(Pair.LinkPair<A, B>, Nat.mul(m, n), vec_prod(A, B, m, n, vm, vn), k1),
          Finite.get(Pair.LinkPair<A, B>, Nat.mul(m, n), vec_prod(A, B, m, n, vm, vn), k2),
          Pair.LinkPair{Finite.get(A, m, vm, i2), Finite.get(B, n, vn, j2)},
          same,
          get_vec_prod_unpack(A, B, m, n, vm, vn, k2)))
    +eq_i: {i1 == i2 : Index.At(m)} =
      inj_m(i1, i2, Equal.cong(Pair.LinkPair<A, B>, A, Pair.left(A, B),
        Pair.LinkPair{Finite.get(A, m, vm, i1), Finite.get(B, n, vn, j1)},
        Pair.LinkPair{Finite.get(A, m, vm, i2), Finite.get(B, n, vn, j2)}, pair_eq))
    +eq_j: {j1 == j2 : Index.At(n)} =
      inj_n(j1, j2, Equal.cong(Pair.LinkPair<A, B>, B, Pair.right(A, B),
        Pair.LinkPair{Finite.get(A, m, vm, i1), Finite.get(B, n, vn, j1)},
        Pair.LinkPair{Finite.get(A, m, vm, i2), Finite.get(B, n, vn, j2)}, pair_eq))
    +eq_u: {u1 == u2 : Pair.LinkPair<Index.At(m), Index.At(n)>} =
      Equal.trans(Pair.LinkPair<Index.At(m), Index.At(n)>,
        u1, Pair.LinkPair{i1, j1}, u2,
        pair_eta(Index.At(m), Index.At(n), u1),
        Equal.trans(Pair.LinkPair<Index.At(m), Index.At(n)>,
          Pair.LinkPair{i1, j1}, Pair.LinkPair{i2, j2}, u2,
          Pair.ext(Index.At(m), Index.At(n), i1, i2, j1, j2, eq_i, eq_j),
          Equal.sym(Pair.LinkPair<Index.At(m), Index.At(n)>,
            u2, Pair.LinkPair{i2, j2}, pair_eta(Index.At(m), Index.At(n), u2))))
    Equal.trans(Index.At(Nat.mul(m, n)), k1, prod_pack_pair(m, n, u1), k2,
      Equal.sym(Index.At(Nat.mul(m, n)), prod_pack_pair(m, n, u1), k1,
        prod_idx_pack_unpack(m, n, k1)),
      Equal.trans(Index.At(Nat.mul(m, n)),
        prod_pack_pair(m, n, u1), prod_pack_pair(m, n, u2), k2,
        Equal.cong(Pair.LinkPair<Index.At(m), Index.At(n)>, Index.At(Nat.mul(m, n)),
          p => prod_pack_pair(m, n, p), u1, u2, eq_u),
        prod_idx_pack_unpack(m, n, k2)))

def vec_all_prod_unzip_step(-A: Data, -B: Data, -P: A -> Type, -Q: B -> Type,
    +r: Nat, +x: A, +y: B, +rest: Finite.Vec(Pair.LinkPair<A, B>, r),
    px: P(x), qy: Q(y),
    sub: VecAll(A, P, r, vec_pair_fst(A, B, r, rest)) &
         VecAll(B, Q, r, vec_pair_snd(A, B, r, rest))) ->
    VecAll(A, P, 1n+r, Finite.Cell{x, vec_pair_fst(A, B, r, rest)}) &
    VecAll(B, Q, 1n+r, Finite.Cell{y, vec_pair_snd(A, B, r, rest)}):
  match sub:
    case (all_p, all_q):
      ((px, all_p), (qy, all_q))

def vec_all_prod_unzip(-A: Data, -B: Data, -P: A -> Type, -Q: B -> Type,
    +k: Nat, +ps: Finite.Vec(Pair.LinkPair<A, B>, k),
    all: VecAll(Pair.LinkPair<A, B>, ProdPred(A, B, P, Q), k, ps)) ->
    VecAll(A, P, k, vec_pair_fst(A, B, k, ps)) &
    VecAll(B, Q, k, vec_pair_snd(A, B, k, ps)):
  match k:
    case 0n: (Unit{}, Unit{})
    case 1n+r:
      match ps:
        case Finite.Cell{Pair.LinkPair{x, y}, rest}:
          match all:
            case ((px, qy), tl):
              vec_all_prod_unzip_step(A, B, P, Q, r, x, y, rest, px, qy,
                vec_all_prod_unzip(A, B, P, Q, r, rest, tl))

def prod_hits_zip(-A: Data, -B: Data, +m: Nat, +n: Nat,
    +vm: Finite.Vec(A, m), +vn: Finite.Vec(B, n),
    +k: Nat, +ps: Finite.Vec(Pair.LinkPair<A, B>, k),
    hits_m: VecHits(A, m, vm, k, vec_pair_fst(A, B, k, ps)),
    hits_n: VecHits(B, n, vn, k, vec_pair_snd(A, B, k, ps))) ->
    VecHits(Pair.LinkPair<A, B>, Nat.mul(m, n), vec_prod(A, B, m, n, vm, vn), k, ps):
  match k:
    case 0n: Unit{}
    case 1n+r:
      match ps:
        case Finite.Cell{Pair.LinkPair{x, y}, rest}:
          match hits_m:
            case Finite.Cell{HitIndex{i, eq_i}, hm_rest}:
              match hits_n:
                case Finite.Cell{HitIndex{j, eq_j}, hn_rest}:
                  Finite.Cell{
                    HitIndex{prod_idx_pack(m, n, i, j),
                      Equal.trans(Pair.LinkPair<A, B>,
                        Finite.get(Pair.LinkPair<A, B>, Nat.mul(m, n),
                          vec_prod(A, B, m, n, vm, vn), prod_idx_pack(m, n, i, j)),
                        Pair.LinkPair{Finite.get(A, m, vm, i), Finite.get(B, n, vn, j)},
                        Pair.LinkPair{x, y},
                        get_vec_prod_pack(A, B, m, n, vm, vn, i, j),
                        Pair.ext(A, B, Finite.get(A, m, vm, i), x, Finite.get(B, n, vn, j), y, eq_i, eq_j))},
                    prod_hits_zip(A, B, m, n, vm, vn, r, rest, hm_rest, hn_rest)}

def prod_cover_pair(-A: Data, -B: Data, -P: A -> Type, -Q: B -> Type,
    +m: Nat, +n: Nat, +vm: Finite.Vec(A, m), +vn: Finite.Vec(B, n),
    cover_m: BatchCover(A, P, m, vm), cover_n: BatchCover(B, Q, n, vn),
    +k: Nat, +ps: Finite.Vec(Pair.LinkPair<A, B>, k),
    pair: VecAll(A, P, k, vec_pair_fst(A, B, k, ps)) &
          VecAll(B, Q, k, vec_pair_snd(A, B, k, ps))) ->
    VecHits(Pair.LinkPair<A, B>, Nat.mul(m, n), vec_prod(A, B, m, n, vm, vn), k, ps):
  match pair:
    case (all_p, all_q):
      prod_hits_zip(A, B, m, n, vm, vn, k, ps,
        cover_m(k, vec_pair_fst(A, B, k, ps), all_p),
        cover_n(k, vec_pair_snd(A, B, k, ps), all_q))

# [proof->req~clafer-constraint-semantic-laws~1]
def prod_has_card(-A: Data, -B: Data, -P: A -> Type, -Q: B -> Type,
    +m: Nat, +n: Nat, hm: HasCard(A, P, m), hn: HasCard(B, Q, n)) ->
    HasCard(Pair.LinkPair<A, B>, ProdPred(A, B, P, Q), Nat.mul(m, n)):
  match hm:
    case (+vm, (bs_m, (inj_m, cover_m))):
      match hn:
        case (+vn, (bs_n, (inj_n, cover_n))):
          (vec_prod(A, B, m, n, vm, vn),
           (k => ks =>
              prod_sound_zip(A, B, P, Q, m, n, vm, vn, k, ks,
                bs_m(k, vec_unpack_fst(m, n, k, ks)),
                bs_n(k, vec_unpack_snd(m, n, k, ks))),
            (prod_vec_inj(A, B, m, n, vm, vn, inj_m, inj_n),
             k => ps => all_pq =>
               prod_cover_pair(A, B, P, Q, m, n, vm, vn, cover_m, cover_n, k, ps,
                 vec_all_prod_unzip(A, B, P, Q, k, ps, all_pq)))))

def vec_all_prod_to_pair(-U: Data, -A: U -> Type, -B: U -> Type,
    +k: Nat, +ps: Finite.Vec(ObjPair(U), k),
    all: VecAll(ObjPair(U), ProdPred(U, U, A, B), k, ps)) ->
    VecAll(ObjPair(U), PairPred(U, x => y => A(x) & B(y)), k, ps):
  match k:
    case 0n: Unit{}
    case 1n+r:
      match ps:
        case Finite.Cell{Pair.LinkPair{x, y}, rest}:
          match all:
            case (hd, tl): (hd, vec_all_prod_to_pair(U, A, B, r, rest, tl))

def vec_all_pair_to_prod(-U: Data, -A: U -> Type, -B: U -> Type,
    +k: Nat, +ps: Finite.Vec(ObjPair(U), k),
    all: VecAll(ObjPair(U), PairPred(U, x => y => A(x) & B(y)), k, ps)) ->
    VecAll(ObjPair(U), ProdPred(U, U, A, B), k, ps):
  match k:
    case 0n: Unit{}
    case 1n+r:
      match ps:
        case Finite.Cell{Pair.LinkPair{x, y}, rest}:
          match all:
            case (hd, tl): (hd, vec_all_pair_to_prod(U, A, B, r, rest, tl))

def batch_same_prod_pair(-U: Data, -A: U -> Type, -B: U -> Type) ->
    BatchSame(ObjPair(U), ProdPred(U, U, A, B), PairPred(U, x => y => A(x) & B(y))):
  (k => ps => all => vec_all_prod_to_pair(U, A, B, k, ps, all),
   k => ps => all => vec_all_pair_to_prod(U, A, B, k, ps, all))

# Specialized product cardinality for binary relations over U x U.
# [proof->req~clafer-constraint-semantic-laws~1]
def pair_has_card(-U: Data, -A: U -> Type, -B: U -> Type,
    +m: Nat, +n: Nat, hm: HasCard(U, A, m), hn: HasCard(U, B, n)) ->
    HasCard(ObjPair(U), PairPred(U, x => y => A(x) & B(y)), Nat.mul(m, n)):
  has_card_congr(ObjPair(U), ProdPred(U, U, A, B), PairPred(U, x => y => A(x) & B(y)),
    Nat.mul(m, n), batch_same_prod_pair(U, A, B), prod_has_card(U, U, A, B, m, n, hm, hn))

# ============================================================================
# 7. Non-finiteness of Z.Integer and valid integer realization domains
# ============================================================================

def max_nat_of(+a: Nat, +b: Nat, ord: Order.Order<a, b>) -> Nat:
  match ord:
    case Order.Fits{proof}: b
    case Order.Over{proof}: a

def max_nat(+a: Nat, +b: Nat) -> Nat:
  max_nat_of(a, b, Order.compare(a, b))

def max_nat_ge_left_of(+a: Nat, +b: Nat, ord: Order.Order<a, b>) ->
    Order.LE(a, max_nat_of(a, b, ord)):
  match ord:
    case Order.Fits{proof}: proof
    case Order.Over{proof}: Order.refl(a)

def max_nat_ge_right_of(+a: Nat, +b: Nat, ord: Order.Order<a, b>) ->
    Order.LE(b, max_nat_of(a, b, ord)):
  match ord:
    case Order.Fits{proof}: Order.refl(b)
    case Order.Over{proof}: OrderNat.trans(b, 1n+b, a, Natural.step(b, b, Order.refl(b)), proof)

def max_nat_ge_left(+a: Nat, +b: Nat) -> Order.LE(a, max_nat(a, b)):
  max_nat_ge_left_of(a, b, Order.compare(a, b))

def max_nat_ge_right(+a: Nat, +b: Nat) -> Order.LE(b, max_nat(a, b)):
  max_nat_ge_right_of(a, b, Order.compare(a, b))

def max_mag(+n: Nat, vec: Finite.Vec(Z.Integer, n)) -> Nat:
  match n:
    case 0n: 0n
    case 1n+p:
      match vec:
        case Finite.Cell{z, rest}:
          max_nat(Z.magnitude(z), max_mag(p, rest))

def mag_le_max_mag(+n: Nat, +vec: Finite.Vec(Z.Integer, n), +i: Index.At(n)) ->
    Order.LE(Z.magnitude(Finite.get(Z.Integer, n, vec, i)), max_mag(n, vec)):
  match n:
    case 0n:
      Index.absurd(Order.LE(Z.magnitude(Finite.get(Z.Integer, 0n, vec, i)), 0n), i)
    case 1n+p:
      match vec:
        case Finite.Cell{z, rest}:
          match i:
            case Index.ZeroIndex{}:
              max_nat_ge_left(Z.magnitude(z), max_mag(p, rest))
            case Index.NextIndex{j}:
              OrderNat.trans(
                Z.magnitude(Finite.get(Z.Integer, p, rest, j)),
                max_mag(p, rest),
                max_nat(Z.magnitude(z), max_mag(p, rest)),
                mag_le_max_mag(p, rest, j),
                max_nat_ge_right(Z.magnitude(z), max_mag(p, rest)))

def not_succ_le_self(+m: Nat, le: Order.LE(1n+m, m)) -> Empty:
  match m:
    case 0n: le
    case 1n+p: not_succ_le_self(p, le)

def refute_fresh_integer(+n: Nat, +zvec: Finite.Vec(Z.Integer, n), +i: Index.At(n),
    eq: {Finite.get(Z.Integer, n, zvec, i) == Z.Nonnegative{1n+max_mag(n, zvec)} : Z.Integer}) -> Empty:
  +m: Nat = max_mag(n, zvec)
  +mag_eq: {Z.magnitude(Finite.get(Z.Integer, n, zvec, i)) == 1n+m : Nat} =
    Equal.cong(Z.Integer, Nat, Z.magnitude,
      Finite.get(Z.Integer, n, zvec, i), Z.Nonnegative{1n+m}, eq)
  not_succ_le_self(m,
    (%mag_eq : Order.LE(_, m)
     mag_le_max_mag(n, zvec, i)))

def refute_fresh_hit(+n: Nat, +vec: Finite.Vec(Z.Integer, n),
    hit: &i: Index.At(n) -> {Finite.get(Z.Integer, n, vec, i) == Z.Nonnegative{1n+max_mag(n, vec)} : Z.Integer}) -> Empty:
  match hit:
    case (+i, eq): refute_fresh_integer(n, vec, i, eq)

def z_integer_not_finite_at(+n: Nat, hn: HasCard(Z.Integer, _ => Unit, n)) -> Empty:
  match hn:
    case (+vec, (bs, (inj, cover))):
      refute_fresh_hit(n, vec,
        has_card_cover_at(Z.Integer, _ => Unit, n, vec, cover, Z.Nonnegative{1n+max_mag(n, vec)}, Unit{}))

# The complete type of mathematical integers is constructively non-finite.
# [proof->req~clafer-constraint-semantic-laws~1]
def z_integer_not_finite() -> NotFinite(Z.Integer, _ => Unit):
  n => hn => z_integer_not_finite_at(n, hn)

def VecEncoded(-U: Data, -encode: Z.Integer -> U, +n: Nat,
    +vec: Finite.Vec(U, n), +zvec: Finite.Vec(Z.Integer, n)) -> Data:
  match n:
    case 0n: Unit
    case 1n+p:
      match vec zvec:
        case Finite.Cell{u, ut} Finite.Cell{z, zt}:
          Finite.Cell<{u == encode(z) : U}, VecEncoded(U, encode, p, ut, zt)>

def vec_encoded_get(-U: Data, -encode: Z.Integer -> U, +n: Nat,
    +vec: Finite.Vec(U, n), +zvec: Finite.Vec(Z.Integer, n),
    +eqs: VecEncoded(U, encode, n, vec, zvec), +i: Index.At(n)) ->
    {Finite.get(U, n, vec, i) == encode(Finite.get(Z.Integer, n, zvec, i)) : U}:
  match n:
    case 0n:
      Index.absurd(
        {Finite.get(U, 0n, vec, i) == encode(Finite.get(Z.Integer, 0n, zvec, i)) : U}, i)
    case 1n+p:
      match vec zvec eqs:
        case Finite.Cell{u, ut} Finite.Cell{z, zt} Finite.Cell{eq_hd, eq_tl}:
          match i:
            case Index.ZeroIndex{}: eq_hd
            case Index.NextIndex{j}: vec_encoded_get(U, encode, p, ut, zt, eq_tl, j)

def unpack_in_domain_step(-U: Data, -encode: Z.Integer -> U, +p: Nat,
    +u: U, +ut: Finite.Vec(U, p), +z: Z.Integer, +eq_z: {u == encode(z) : U},
    rest: &zt: Finite.Vec(Z.Integer, p) -> VecEncoded(U, encode, p, ut, zt)) ->
    &zvec: Finite.Vec(Z.Integer, 1n+p) -> VecEncoded(U, encode, 1n+p, Finite.Cell{u, ut}, zvec):
  match rest:
    case (+zt, eq_tl):
      (Finite.Cell{z, zt}, Finite.Cell{eq_z, eq_tl})

def unpack_in_domain(-U: Data, -encode: Z.Integer -> U, -decode: U -> Z.Integer,
    +n: Nat, +vec: Finite.Vec(U, n),
    all: VecAll(U, x => R.InDomain(U, R.Code{Fn.Code{encode}, Fn.Code{decode}}, x), n, vec)) ->
    &zvec: Finite.Vec(Z.Integer, n) -> VecEncoded(U, encode, n, vec, zvec):
  match n:
    case 0n:
      match vec:
        case Unit{}: (Unit{}, Unit{})
    case 1n+p:
      match vec:
        case Finite.Cell{u, ut}:
          match all:
            case ((+z, eq_z), tl):
              unpack_in_domain_step(U, encode, p, u, ut, z, eq_z,
                unpack_in_domain(U, encode, decode, p, ut, tl))

def refute_encoded_hit(-U: Data, -encode: Z.Integer -> U,
    +n: Nat, +vec: Finite.Vec(U, n), +zvec: Finite.Vec(Z.Integer, n),
    +eqs: VecEncoded(U, encode, n, vec, zvec),
    enc_inj: @+a: Z.Integer -> @+b: Z.Integer -> {encode(a) == encode(b) : U} -> {a == b : Z.Integer},
    +u: U, +eq_u: {u == encode(Z.Nonnegative{1n+max_mag(n, zvec)}) : U},
    hit: &i: Index.At(n) -> {Finite.get(U, n, vec, i) == u : U}) -> Empty:
  match hit:
    case (+i, eq_i):
      +fresh: Z.Integer = Z.Nonnegative{1n+max_mag(n, zvec)}
      refute_fresh_integer(n, zvec, i,
        enc_inj(Finite.get(Z.Integer, n, zvec, i), fresh,
          Equal.trans(U,
            encode(Finite.get(Z.Integer, n, zvec, i)),
            Finite.get(U, n, vec, i),
            encode(fresh),
            Equal.sym(U,
              Finite.get(U, n, vec, i),
              encode(Finite.get(Z.Integer, n, zvec, i)),
              vec_encoded_get(U, encode, n, vec, zvec, eqs, i)),
            Equal.trans(U, Finite.get(U, n, vec, i), u, encode(fresh), eq_i, eq_u))))

def realization_super_enc(-U: Data, -encode: Z.Integer -> U, -decode: U -> Z.Integer, -P: U -> Type,
    +n: Nat, +vec: Finite.Vec(U, n), +zvec: Finite.Vec(Z.Integer, n),
    +eqs: VecEncoded(U, encode, n, vec, zvec),
    enc_inj: @+a: Z.Integer -> @+b: Z.Integer -> {encode(a) == encode(b) : U} -> {a == b : Z.Integer},
    from_dom: SubsetObj(U, x => R.InDomain(U, R.Code{Fn.Code{encode}, Fn.Code{decode}}, x), P),
    cover: BatchCover(U, P, n, vec),
    enc_at: &u: U -> {u == encode(Z.Nonnegative{1n+max_mag(n, zvec)}) : U}) -> Empty:
  match enc_at:
    case (+u, eq_u):
      +fresh: Z.Integer = Z.Nonnegative{1n+max_mag(n, zvec)}
      +eq_u: {u == encode(fresh) : U} = eq_u
      refute_encoded_hit(U, encode, n, vec, zvec, eqs, enc_inj, u, eq_u,
        has_card_cover_at(U, P, n, vec, cover, u, from_dom(u, (fresh, eq_u))))

def realization_super_zvec(-U: Data, -encode: Z.Integer -> U, -decode: U -> Z.Integer, -P: U -> Type,
    enc_live: Fn.Realizes(Z.Integer, U, Fn.Code{encode}),
    enc_inj: @+a: Z.Integer -> @+b: Z.Integer -> {encode(a) == encode(b) : U} -> {a == b : Z.Integer},
    from_dom: SubsetObj(U, x => R.InDomain(U, R.Code{Fn.Code{encode}, Fn.Code{decode}}, x), P),
    +n: Nat, +vec: Finite.Vec(U, n), cover: BatchCover(U, P, n, vec),
    unpacked: &zvec: Finite.Vec(Z.Integer, n) -> VecEncoded(U, encode, n, vec, zvec)) -> Empty:
  match unpacked:
    case (+zvec, eqs):
      +eqs: VecEncoded(U, encode, n, vec, zvec) = eqs
      realization_super_enc(U, encode, decode, P, n, vec, zvec, eqs, enc_inj, from_dom, cover,
        enc_live(Z.Nonnegative{1n+max_mag(n, zvec)}))

def realization_super_at(-U: Data, -encode: Z.Integer -> U, -decode: U -> Z.Integer, -P: U -> Type,
    enc_live: Fn.Realizes(Z.Integer, U, Fn.Code{encode}),
    enc_inj: @+a: Z.Integer -> @+b: Z.Integer -> {encode(a) == encode(b) : U} -> {a == b : Z.Integer},
    to_dom: BatchSubset(U, P, x => R.InDomain(U, R.Code{Fn.Code{encode}, Fn.Code{decode}}, x)),
    from_dom: SubsetObj(U, x => R.InDomain(U, R.Code{Fn.Code{encode}, Fn.Code{decode}}, x), P),
    +n: Nat, hn: HasCard(U, P, n)) -> Empty:
  match hn:
    case (+vec, (bs, (inj, cover))):
      realization_super_zvec(U, encode, decode, P, enc_live, enc_inj, from_dom, n, vec, cover,
        unpack_in_domain(U, encode, decode, n, vec,
          to_dom(n, vec, has_card_sound_all(U, P, n, vec, bs))))

# Any predicate extensionally matching a valid integer realization domain is non-finite.
# [proof->req~clafer-constraint-semantic-laws~1]
def realization_super_not_finite(-U: Data, +r: R.Code<U>, -P: U -> Type,
    rv: R.Valid(U, r),
    to_dom: BatchSubset(U, P, x => R.InDomain(U, r, x)),
    from_dom: SubsetObj(U, x => R.InDomain(U, r, x), P)) -> NotFinite(U, P):
  match r:
    case R.Code{Fn.Code{encode}, Fn.Code{decode}}:
      match rv:
        case ((enc_live, enc_inj), (dec_live, inv)):
          n => hn => realization_super_at(U, encode, decode, P, enc_live, enc_inj, to_dom, from_dom, n, hn)

# Any valid integer realization domain is constructively non-finite.
# [proof->req~clafer-constraint-semantic-laws~1]
def realization_domain_not_finite(-U: Data, +r: R.Code<U>, rv: R.Valid(U, r)) ->
    NotFinite(U, x => R.InDomain(U, r, x)):
  realization_super_not_finite(U, r, x => R.InDomain(U, r, x), rv,
    batch_subset_refl(U, x => R.InDomain(U, r, x)),
    subset_obj_refl(U, x => R.InDomain(U, r, x)))

def vec_all_domain_member_forward(-U: Data, +r: R.Code<U>, +k: Nat, +xs: Finite.Vec(U, k),
    all: VecAll(U, x => Vertex.Contains(U, R.domain(U, r), x), k, xs)) ->
    VecAll(U, x => R.InDomain(U, r, x), k, xs):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match xs:
        case Finite.Cell{x, xt}:
          match all:
            case (hd, tl):
              (R.member_forward(U, r, x, hd),
               vec_all_domain_member_forward(U, r, p, xt, tl))

# The realization domain vertex R.domain(U, r) is constructively non-finite.
# [proof->req~clafer-constraint-semantic-laws~1]
def realization_vertex_not_finite(-U: Data, +r: R.Code<U>, rv: R.Valid(U, r)) ->
    NotFinite(U, x => Vertex.Contains(U, R.domain(U, r), x)):
  realization_super_not_finite(U, r, x => Vertex.Contains(U, R.domain(U, r), x), rv,
    k => xs => all => vec_all_domain_member_forward(U, r, k, xs, all),
    x => mem => R.member_backward(U, r, x, mem))
