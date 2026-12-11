import Base
import ./Candidate.bend as Candidate
import ../structural_semantics/Core.bend as Core
import ../structural_semantics/Structural.bend as Structural
import ../compile_structure/Lookup.bend as Lookup
import ../compile_structure/DecideWF.bend as DecideWF
import ../../DPGraph/admitted/Span.bend as Ends
import ../../DPGraph/isomorphism/Iso.bend as Iso
import ../../DPGraph/multiplicity/Batch.bend as Batch
import ../../DPGraph/multiplicity/BatchedIso.bend as BatchedIso
import ../../DPGraph/multiplicity/Embedding.bend as Embedding
import ../../DPGraph/multiplicity/Finite.bend as Finite
import ../../DPGraph/multiplicity/Range.bend as Range
import ../../DPGraph/navigation/FiniteCount.bend as FiniteCount
import ../../DPGraph/navigation/FiniteOrder.bend as Order
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Builtin

# SoSyM Table 3 / Appendix 1; Clafer.Verification.Finite (multiplicityChecks,
# groupChecks, CountInRange): constructive finite filter/count over boolean
# vectors, range decision procedures, and FiniteCount.Presentation witnesses
# bridging CountInRange and Range.InRange for ContainsFiber and ChildFiber.

# ============================================================================
# Section 1: Constructive Finite Filter & Count Over Finite.Vec(Bool, size)
# ============================================================================

# [impl->req~clafer-finite-checker~1]
def count_true(+size: Nat, +flags: Finite.Vec(Bool,size)) -> Nat:
  match size:
    case 0n: 0n
    case 1n+p:
      match flags:
        case Finite.Cell{h,t}:
          match h:
            case False{}: count_true(p,t)
            case True{}: 1n+count_true(p,t)

def enum_true_true(+p: Nat, +t: Finite.Vec(Bool,p),
    rec: @+k: Index.At(count_true(p,t)) -> Index.At(p),
    +j: Index.At(1n+count_true(p,t))) -> Index.At(1n+p):
  match j:
    case Index.ZeroIndex{}: Index.ZeroIndex{}
    case Index.NextIndex{k}: Index.NextIndex{rec(k)}

def enum_true_fn(+size: Nat, +flags: Finite.Vec(Bool,size)) ->
    @+j: Index.At(count_true(size,flags)) -> Index.At(size):
  match size:
    case 0n: j => Index.absurd(Index.At(0n),j)
    case 1n+p:
      match flags:
        case Finite.Cell{h,t}:
          match h:
            case False{}: j => Index.NextIndex{enum_true_fn(p,t)(j)}
            case True{}: j => enum_true_true(p,t,k => enum_true_fn(p,t)(k),j)

# [impl->req~clafer-finite-checker~1]
def enum_true(+size: Nat, +flags: Finite.Vec(Bool,size),
    +j: Index.At(count_true(size,flags))) -> Index.At(size):
  enum_true_fn(size,flags)(j)

def enum_true_ok_true(+p: Nat, +t: Finite.Vec(Bool,p),
    rec: @+k: Index.At(count_true(p,t)) ->
      {Finite.get(Bool,p,t,enum_true(p,t,k)) == True{} : Bool},
    +j: Index.At(1n+count_true(p,t))) ->
    {Finite.get(Bool,1n+p,Finite.Cell{True{},t},
       enum_true_true(p,t,k => enum_true_fn(p,t)(k),j)) == True{} : Bool}:
  match j:
    case Index.ZeroIndex{}: {==}
    case Index.NextIndex{k}: rec(k)

def enum_true_ok_fn(+size: Nat, +flags: Finite.Vec(Bool,size)) ->
    @+j: Index.At(count_true(size,flags)) ->
      {Finite.get(Bool,size,flags,enum_true(size,flags,j)) == True{} : Bool}:
  match size:
    case 0n:
      j => Index.absurd({Finite.get(Bool,0n,flags,enum_true(0n,flags,j)) == True{} : Bool},j)
    case 1n+p:
      match flags:
        case Finite.Cell{h,t}:
          match h:
            case False{}: j => enum_true_ok_fn(p,t)(j)
            case True{}: j => enum_true_ok_true(p,t,k => enum_true_ok_fn(p,t)(k),j)

# [proof->req~clafer-finite-checker~1]
def enum_true_ok(+size: Nat, +flags: Finite.Vec(Bool,size),
    +j: Index.At(count_true(size,flags))) ->
    {Finite.get(Bool,size,flags,enum_true(size,flags,j)) == True{} : Bool}:
  enum_true_ok_fn(size,flags)(j)

def enum_true_inj_true(+p: Nat, +t: Finite.Vec(Bool,p),
    rec: @+k1: Index.At(count_true(p,t)) -> @+k2: Index.At(count_true(p,t)) ->
      {enum_true(p,t,k1) == enum_true(p,t,k2) : Index.At(p)} ->
      {k1 == k2 : Index.At(count_true(p,t))},
    +j1: Index.At(1n+count_true(p,t)), +j2: Index.At(1n+count_true(p,t))) ->
    {enum_true_true(p,t,k => enum_true_fn(p,t)(k),j1) ==
     enum_true_true(p,t,k => enum_true_fn(p,t)(k),j2) : Index.At(1n+p)} ->
    {j1 == j2 : Index.At(1n+count_true(p,t))}:
  match j1 j2:
    case Index.ZeroIndex{} Index.ZeroIndex{}:
      same => {==}
    case Index.ZeroIndex{} Index.NextIndex{k2}:
      same =>
        Index.absurd({Index.ZeroIndex{} == Index.NextIndex{k2} : Index.At(1n+count_true(p,t))},
          Finite.zero_next(p,enum_true(p,t,k2),same))
    case Index.NextIndex{k1} Index.ZeroIndex{}:
      same =>
        Index.absurd({Index.NextIndex{k1} == Index.ZeroIndex{} : Index.At(1n+count_true(p,t))},
          Finite.zero_next(p,enum_true(p,t,k1),
            Equal.sym(Index.At(1n+p),Index.NextIndex{enum_true(p,t,k1)},Index.ZeroIndex{},same)))
    case Index.NextIndex{k1} Index.NextIndex{k2}:
      same =>
        Equal.cong(Index.At(count_true(p,t)),Index.At(1n+count_true(p,t)),
          Index.next(count_true(p,t)),k1,k2,
          rec(k1,k2,Finite.next_injective(p,enum_true(p,t,k1),enum_true(p,t,k2),same)))

def enum_true_injective_fn(+size: Nat, +flags: Finite.Vec(Bool,size)) ->
    @+j1: Index.At(count_true(size,flags)) -> @+j2: Index.At(count_true(size,flags)) ->
    {enum_true(size,flags,j1) == enum_true(size,flags,j2) : Index.At(size)} ->
    {j1 == j2 : Index.At(count_true(size,flags))}:
  match size:
    case 0n:
      j1 => j2 => same => Index.absurd({j1 == j2 : Index.At(0n)},j1)
    case 1n+p:
      match flags:
        case Finite.Cell{h,t}:
          match h:
            case False{}:
              j1 => j2 => same =>
                enum_true_injective_fn(p,t)(j1,j2,
                  Finite.next_injective(p,enum_true(p,t,j1),enum_true(p,t,j2),same))
            case True{}:
              j1 => j2 =>
                enum_true_inj_true(p,t,
                  k1 => k2 => eq => enum_true_injective_fn(p,t)(k1,k2,eq),j1,j2)

# [proof->req~clafer-finite-checker~1]
def enum_true_injective(+size: Nat, +flags: Finite.Vec(Bool,size),
    +j1: Index.At(count_true(size,flags)), +j2: Index.At(count_true(size,flags)),
    same: {enum_true(size,flags,j1) == enum_true(size,flags,j2) : Index.At(size)}) ->
    {j1 == j2 : Index.At(count_true(size,flags))}:
  enum_true_injective_fn(size,flags)(j1,j2,same)

def pos_of_true_false(+p: Nat, +t: Finite.Vec(Bool,p),
    rec: @+y: Index.At(p) -> @+hy: {Finite.get(Bool,p,t,y) == True{} : Bool} ->
      Index.At(count_true(p,t)),
    +x: Index.At(1n+p)) ->
    @+hx: {Finite.get(Bool,1n+p,Finite.Cell{False{},t},x) == True{} : Bool} ->
    Index.At(count_true(p,t)):
  match x:
    case Index.ZeroIndex{}:
      hx => Index.absurd(Index.At(count_true(p,t)),Logic.false_true(hx))
    case Index.NextIndex{y}:
      hy => rec(y,hy)

def pos_of_true_true(+p: Nat, +t: Finite.Vec(Bool,p),
    rec: @+y: Index.At(p) -> @+hy: {Finite.get(Bool,p,t,y) == True{} : Bool} ->
      Index.At(count_true(p,t)),
    +x: Index.At(1n+p)) ->
    @+hx: {Finite.get(Bool,1n+p,Finite.Cell{True{},t},x) == True{} : Bool} ->
    Index.At(1n+count_true(p,t)):
  match x:
    case Index.ZeroIndex{}:
      hx => Index.ZeroIndex{}
    case Index.NextIndex{y}:
      hy => Index.NextIndex{rec(y,hy)}

def pos_of_true_fn(+size: Nat, +flags: Finite.Vec(Bool,size)) ->
    @+x: Index.At(size) -> @+hx: {Finite.get(Bool,size,flags,x) == True{} : Bool} ->
    Index.At(count_true(size,flags)):
  match size:
    case 0n:
      x => hx => Index.absurd(Index.At(0n),x)
    case 1n+p:
      match flags:
        case Finite.Cell{h,t}:
          match h:
            case False{}:
              x => pos_of_true_false(p,t,y => hy => pos_of_true_fn(p,t)(y,hy),x)
            case True{}:
              x => pos_of_true_true(p,t,y => hy => pos_of_true_fn(p,t)(y,hy),x)

# [impl->req~clafer-finite-checker~1]
def pos_of_true(+size: Nat, +flags: Finite.Vec(Bool,size),
    +x: Index.At(size), +hx: {Finite.get(Bool,size,flags,x) == True{} : Bool}) ->
    Index.At(count_true(size,flags)):
  pos_of_true_fn(size,flags)(x,hx)

def enum_pos_false(+p: Nat, +t: Finite.Vec(Bool,p),
    rec: @+y: Index.At(p) -> @+hy: {Finite.get(Bool,p,t,y) == True{} : Bool} ->
      {enum_true(p,t,pos_of_true(p,t,y,hy)) == y : Index.At(p)},
    +x: Index.At(1n+p)) ->
    @+hx: {Finite.get(Bool,1n+p,Finite.Cell{False{},t},x) == True{} : Bool} ->
    {Index.NextIndex{enum_true(p,t,pos_of_true_false(p,t,y => hy => pos_of_true_fn(p,t)(y,hy),x)(hx))} == x : Index.At(1n+p)}:
  match x:
    case Index.ZeroIndex{}:
      hx =>
        Index.absurd(
          {Index.NextIndex{enum_true(p,t,Index.absurd(Index.At(count_true(p,t)),Logic.false_true(hx)))} ==
           Index.ZeroIndex{} : Index.At(1n+p)},
          Logic.false_true(hx))
    case Index.NextIndex{y}:
      hy =>
        Equal.cong(Index.At(p),Index.At(1n+p),Index.next(p),
          enum_true(p,t,pos_of_true(p,t,y,hy)),y,rec(y,hy))

def enum_pos_true(+p: Nat, +t: Finite.Vec(Bool,p),
    rec: @+y: Index.At(p) -> @+hy: {Finite.get(Bool,p,t,y) == True{} : Bool} ->
      {enum_true(p,t,pos_of_true(p,t,y,hy)) == y : Index.At(p)},
    +x: Index.At(1n+p)) ->
    @+hx: {Finite.get(Bool,1n+p,Finite.Cell{True{},t},x) == True{} : Bool} ->
    {enum_true_true(p,t,k => enum_true_fn(p,t)(k),
       pos_of_true_true(p,t,y => hy => pos_of_true_fn(p,t)(y,hy),x)(hx)) == x : Index.At(1n+p)}:
  match x:
    case Index.ZeroIndex{}:
      hx => {==}
    case Index.NextIndex{y}:
      hy =>
        Equal.cong(Index.At(p),Index.At(1n+p),Index.next(p),
          enum_true(p,t,pos_of_true(p,t,y,hy)),y,rec(y,hy))

def enum_pos_roundtrip_fn(+size: Nat, +flags: Finite.Vec(Bool,size)) ->
    @+x: Index.At(size) -> @+hx: {Finite.get(Bool,size,flags,x) == True{} : Bool} ->
    {enum_true(size,flags,pos_of_true(size,flags,x,hx)) == x : Index.At(size)}:
  match size:
    case 0n:
      x => hx => Index.absurd({enum_true(0n,flags,pos_of_true(0n,flags,x,hx)) == x : Index.At(0n)},x)
    case 1n+p:
      match flags:
        case Finite.Cell{h,t}:
          match h:
            case False{}:
              x => enum_pos_false(p,t,y => hy => enum_pos_roundtrip_fn(p,t)(y,hy),x)
            case True{}:
              x => enum_pos_true(p,t,y => hy => enum_pos_roundtrip_fn(p,t)(y,hy),x)

# [proof->req~clafer-finite-checker~1]
def enum_pos_roundtrip(+size: Nat, +flags: Finite.Vec(Bool,size),
    +x: Index.At(size), +hx: {Finite.get(Bool,size,flags,x) == True{} : Bool}) ->
    {enum_true(size,flags,pos_of_true(size,flags,x,hx)) == x : Index.At(size)}:
  enum_pos_roundtrip_fn(size,flags)(x,hx)

# [proof->req~clafer-finite-checker~1]
def pos_enum_roundtrip(+size: Nat, +flags: Finite.Vec(Bool,size),
    +j: Index.At(count_true(size,flags)),
    +ok: {Finite.get(Bool,size,flags,enum_true(size,flags,j)) == True{} : Bool}) ->
    {pos_of_true(size,flags,enum_true(size,flags,j),ok) == j : Index.At(count_true(size,flags))}:
  enum_true_injective(size,flags,
    pos_of_true(size,flags,enum_true(size,flags,j),ok),j,
    enum_pos_roundtrip(size,flags,enum_true(size,flags,j),ok))

# [proof->req~clafer-finite-checker~1]
def pos_of_true_injective(+size: Nat, +flags: Finite.Vec(Bool,size),
    +x1: Index.At(size), +h1: {Finite.get(Bool,size,flags,x1) == True{} : Bool},
    +x2: Index.At(size), +h2: {Finite.get(Bool,size,flags,x2) == True{} : Bool},
    same: {pos_of_true(size,flags,x1,h1) == pos_of_true(size,flags,x2,h2) :
      Index.At(count_true(size,flags))}) ->
    {x1 == x2 : Index.At(size)}:
  Equal.trans(Index.At(size),x1,enum_true(size,flags,pos_of_true(size,flags,x1,h1)),x2,
    Equal.sym(Index.At(size),enum_true(size,flags,pos_of_true(size,flags,x1,h1)),x1,
      enum_pos_roundtrip(size,flags,x1,h1)),
    Equal.trans(Index.At(size),
      enum_true(size,flags,pos_of_true(size,flags,x1,h1)),
      enum_true(size,flags,pos_of_true(size,flags,x2,h2)),x2,
      Equal.cong(Index.At(count_true(size,flags)),Index.At(size),
        j => enum_true(size,flags,j),
        pos_of_true(size,flags,x1,h1),pos_of_true(size,flags,x2,h2),same),
      enum_pos_roundtrip(size,flags,x2,h2)))

# ============================================================================
# Section 2: Range Decision Procedure (CountInRange <-> count_in_range_bool)
# ============================================================================

# [impl->req~clafer-finite-checker~1]
def count_upper_bool(+k: Nat, +upper: Builtin.Upper) -> Bool:
  match upper:
    case Builtin.Finite{hi}: DecideWF.is_le_nat(k,hi)
    case Builtin.Unbounded{}: True{}

# [impl->req~clafer-finite-checker~1]
def count_in_range_bool(+r: Builtin.Range, +k: Nat) -> Bool:
  match r:
    case Builtin.Range{lo,hi}:
      Bool.and(DecideWF.is_le_nat(lo,k),count_upper_bool(k,hi))

def count_upper_sound(+k: Nat, +upper: Builtin.Upper,
    h: {count_upper_bool(k,upper) == True{} : Bool}) -> FiniteCount.CountUpper(k,upper):
  match upper:
    case Builtin.Finite{hi}: DecideWF.le_of_bool(k,hi,h)
    case Builtin.Unbounded{}: Unit{}

def count_upper_complete(+k: Nat, +upper: Builtin.Upper,
    cu: FiniteCount.CountUpper(k,upper)) -> {count_upper_bool(k,upper) == True{} : Bool}:
  match upper:
    case Builtin.Finite{hi}: Core.le_to_bool(k,hi,cu)
    case Builtin.Unbounded{}: {==}

# [proof->req~clafer-finite-checker~1]
def count_in_range_sound(+r: Builtin.Range, +k: Nat,
    +h: {count_in_range_bool(r,k) == True{} : Bool}) -> FiniteCount.CountInRange(r,k):
  match r:
    case Builtin.Range{lo,hi}:
      (DecideWF.le_of_bool(lo,k,Lookup.and_left(DecideWF.is_le_nat(lo,k),count_upper_bool(k,hi),h)),
       count_upper_sound(k,hi,Lookup.and_right(DecideWF.is_le_nat(lo,k),count_upper_bool(k,hi),h)))

# [proof->req~clafer-finite-checker~1]
def count_in_range_complete(+r: Builtin.Range, +k: Nat,
    cr: FiniteCount.CountInRange(r,k)) -> {count_in_range_bool(r,k) == True{} : Bool}:
  match r:
    case Builtin.Range{lo,hi}:
      match cr:
        case (hlo,hhi):
          Lookup.and_join(DecideWF.is_le_nat(lo,k),count_upper_bool(k,hi),
            Core.le_to_bool(lo,k,hlo),count_upper_complete(k,hi,hhi))

# ============================================================================
# Section 3: ContainsFiber Presentation & Range Bridge
# ============================================================================

# [impl->req~clafer-finite-checker~1]
def contains_count(+n: Nat, +size: Nat, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), +p: Index.At(size)) -> Nat:
  count_true(size,Candidate.contains_row(n,size,c,d,p))

def contains_rel_pred(+n: Nat, +size: Nat, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), +p: Index.At(size),
    w: Structural.ContainsFiber<n,Index.At(size),Candidate.realize(n,size,c),d,p>,
    j: Index.At(contains_count(n,size,c,d,p))) -> Data:
  {Structural.contains_fiber_obj(n,Index.At(size),Candidate.realize(n,size,c),d,p,w) ==
   enum_true(size,Candidate.contains_row(n,size,c,d,p),j) : Index.At(size)}

def contains_rel_code(+n: Nat, +size: Nat, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), +p: Index.At(size)) ->
    Iso.Code<Structural.ContainsFiber<n,Index.At(size),Candidate.realize(n,size,c),d,p>,
      Index.At(contains_count(n,size,c,d,p))>:
  Iso.Code{contains_rel_pred(n,size,c,d,p)}

def contains_forth_step(+n: Nat, +size: Nat, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), +p: Index.At(size), +q: Nat,
    +w: Structural.ContainsFiber<n,Index.At(size),Candidate.realize(n,size,c),d,p>,
    +wt: Finite.Vec(Structural.ContainsFiber<n,Index.At(size),Candidate.realize(n,size,c),d,p>,q),
    rec: Batch.ForwardAt(Unit,Unit,
      Structural.ContainsFiber<n,Index.At(size),Candidate.realize(n,size,c),d,p>,
      Index.At(contains_count(n,size,c,d,p)),
      Embedding.point(Structural.ContainsFiber<n,Index.At(size),Candidate.realize(n,size,c),d,p>),
      Embedding.point(Index.At(contains_count(n,size,c,d,p))),
      contains_rel_code(n,size,c,d,p),q,wt)) ->
    Batch.ForwardAt(Unit,Unit,
      Structural.ContainsFiber<n,Index.At(size),Candidate.realize(n,size,c),d,p>,
      Index.At(contains_count(n,size,c,d,p)),
      Embedding.point(Structural.ContainsFiber<n,Index.At(size),Candidate.realize(n,size,c),d,p>),
      Embedding.point(Index.At(contains_count(n,size,c,d,p))),
      contains_rel_code(n,size,c,d,p),1n+q,Finite.Cell{w,wt}):
  match rec:
    case (js,rels):
      Structural.with_contains_fiber(n,Index.At(size),Candidate.realize(n,size,c),d,p,
        z => Batch.ForwardAt(Unit,Unit,
          Structural.ContainsFiber<n,Index.At(size),Candidate.realize(n,size,c),d,p>,
          Index.At(contains_count(n,size,c,d,p)),
          Embedding.point(Structural.ContainsFiber<n,Index.At(size),Candidate.realize(n,size,c),d,p>),
          Embedding.point(Index.At(contains_count(n,size,c,d,p))),
          contains_rel_code(n,size,c,d,p),1n+q,Finite.Cell{z,wt}),
        w,
        x => mem => (
          +row: Finite.Vec(Bool,size) = Candidate.contains_row(n,size,c,d,p)
          +hx: {Finite.get(Bool,size,row,x) == True{} : Bool} =
            Candidate.in_contains_to(n,size,c,d,p,x,mem)
          +j: Index.At(contains_count(n,size,c,d,p)) = pos_of_true(size,row,x,hx)
          (Finite.Cell{j,js},
           Finite.Cell{
             Iso.Rel{
               Iso.Witness{Equal.sym(Index.At(size),enum_true(size,row,j),x,enum_pos_roundtrip(size,row,x,hx))},
               Ends.Ends{{==},{==}}},
             rels})
        ))

def contains_forth(+n: Nat, +size: Nat, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), +p: Index.At(size), +len: Nat,
    +ws: Finite.Vec(Structural.ContainsFiber<n,Index.At(size),Candidate.realize(n,size,c),d,p>,len)) ->
    Batch.ForwardAt(Unit,Unit,
      Structural.ContainsFiber<n,Index.At(size),Candidate.realize(n,size,c),d,p>,
      Index.At(contains_count(n,size,c,d,p)),
      Embedding.point(Structural.ContainsFiber<n,Index.At(size),Candidate.realize(n,size,c),d,p>),
      Embedding.point(Index.At(contains_count(n,size,c,d,p))),
      contains_rel_code(n,size,c,d,p),len,ws):
  match len:
    case 0n: (Unit{},Unit{})
    case 1n+q:
      match ws:
        case Finite.Cell{w,wt}:
          contains_forth_step(n,size,c,d,p,q,w,wt,contains_forth(n,size,c,d,p,q,wt))

def contains_back_step(+n: Nat, +size: Nat, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), +p: Index.At(size), +q: Nat,
    +j: Index.At(contains_count(n,size,c,d,p)),
    +jt: Finite.Vec(Index.At(contains_count(n,size,c,d,p)),q),
    rec: Batch.BackwardAt(Unit,Unit,
      Structural.ContainsFiber<n,Index.At(size),Candidate.realize(n,size,c),d,p>,
      Index.At(contains_count(n,size,c,d,p)),
      Embedding.point(Structural.ContainsFiber<n,Index.At(size),Candidate.realize(n,size,c),d,p>),
      Embedding.point(Index.At(contains_count(n,size,c,d,p))),
      contains_rel_code(n,size,c,d,p),q,jt)) ->
    Batch.BackwardAt(Unit,Unit,
      Structural.ContainsFiber<n,Index.At(size),Candidate.realize(n,size,c),d,p>,
      Index.At(contains_count(n,size,c,d,p)),
      Embedding.point(Structural.ContainsFiber<n,Index.At(size),Candidate.realize(n,size,c),d,p>),
      Embedding.point(Index.At(contains_count(n,size,c,d,p))),
      contains_rel_code(n,size,c,d,p),1n+q,Finite.Cell{j,jt}):
  match rec:
    case (ws,rels):
      +row: Finite.Vec(Bool,size) = Candidate.contains_row(n,size,c,d,p)
      +x: Index.At(size) = enum_true(size,row,j)
      +hx: {Finite.get(Bool,size,row,x) == True{} : Bool} = enum_true_ok(size,row,j)
      +w: Structural.ContainsFiber<n,Index.At(size),Candidate.realize(n,size,c),d,p> =
        Structural.ContainsFiber{x,Candidate.in_contains_of(n,size,c,d,p,x,hx)}
      (Finite.Cell{w,ws},
       Finite.Cell{Iso.Rel{Iso.Witness{{==}},Ends.Ends{{==},{==}}},rels})

def contains_back(+n: Nat, +size: Nat, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), +p: Index.At(size), +len: Nat,
    +js: Finite.Vec(Index.At(contains_count(n,size,c,d,p)),len)) ->
    Batch.BackwardAt(Unit,Unit,
      Structural.ContainsFiber<n,Index.At(size),Candidate.realize(n,size,c),d,p>,
      Index.At(contains_count(n,size,c,d,p)),
      Embedding.point(Structural.ContainsFiber<n,Index.At(size),Candidate.realize(n,size,c),d,p>),
      Embedding.point(Index.At(contains_count(n,size,c,d,p))),
      contains_rel_code(n,size,c,d,p),len,js):
  match len:
    case 0n: (Unit{},Unit{})
    case 1n+q:
      match js:
        case Finite.Cell{j,jt}:
          contains_back_step(n,size,c,d,p,q,j,jt,contains_back(n,size,c,d,p,q,jt))

# [proof->req~clafer-finite-checker~1]
def contains_presentation(+n: Nat, +size: Nat, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), +p: Index.At(size)) ->
    FiniteCount.Presentation(
      Structural.ContainsFiber<n,Index.At(size),Candidate.realize(n,size,c),d,p>,
      Index.At(size),
      Structural.contains_fiber_key(n,Index.At(size),Candidate.realize(n,size,c),d,p),
      contains_count(n,size,c,d,p)):
  +row: Finite.Vec(Bool,size) = Candidate.contains_row(n,size,c,d,p)
  +k: Nat = contains_count(n,size,c,d,p)
  +rc: Iso.Code<Structural.ContainsFiber<n,Index.At(size),Candidate.realize(n,size,c),d,p>,Index.At(k)> =
    contains_rel_code(n,size,c,d,p)
  BatchedIso.Iso{
    rc,
    len => ws => contains_forth(n,size,c,d,p,len,ws),
    len => js => contains_back(n,size,c,d,p,len,js),
    w1 => w2 => j1 => j2 => same => r1 => r2 =>
      Structural.with_iso_rel(Unit,Unit,
        Structural.ContainsFiber<n,Index.At(size),Candidate.realize(n,size,c),d,p>,Index.At(k),
        Embedding.point(Structural.ContainsFiber<n,Index.At(size),Candidate.realize(n,size,c),d,p>),
        Embedding.point(Index.At(k)),rc,w1,j1,{j1 == j2 : Index.At(k)},r1,c1 => e1 =>
      Structural.with_iso_rel(Unit,Unit,
        Structural.ContainsFiber<n,Index.At(size),Candidate.realize(n,size,c),d,p>,Index.At(k),
        Embedding.point(Structural.ContainsFiber<n,Index.At(size),Candidate.realize(n,size,c),d,p>),
        Embedding.point(Index.At(k)),rc,w2,j2,{j1 == j2 : Index.At(k)},r2,c2 => e2 =>
        enum_true_injective(size,row,j1,j2,
          Equal.trans(Index.At(size),enum_true(size,row,j1),
            Structural.contains_fiber_obj(n,Index.At(size),Candidate.realize(n,size,c),d,p,w1),
            enum_true(size,row,j2),
            Equal.sym(Index.At(size),
              Structural.contains_fiber_obj(n,Index.At(size),Candidate.realize(n,size,c),d,p,w1),
              enum_true(size,row,j1),
              Structural.unwrap_iso_witness(contains_rel_pred(n,size,c,d,p,w1,j1),c1)),
            Equal.trans(Index.At(size),
              Structural.contains_fiber_obj(n,Index.At(size),Candidate.realize(n,size,c),d,p,w1),
              Structural.contains_fiber_obj(n,Index.At(size),Candidate.realize(n,size,c),d,p,w2),
              enum_true(size,row,j2),same,
              Structural.unwrap_iso_witness(contains_rel_pred(n,size,c,d,p,w2,j2),c2)))))),
    w1 => w2 => j1 => j2 => same => r1 => r2 =>
      Structural.with_iso_rel(Unit,Unit,
        Structural.ContainsFiber<n,Index.At(size),Candidate.realize(n,size,c),d,p>,Index.At(k),
        Embedding.point(Structural.ContainsFiber<n,Index.At(size),Candidate.realize(n,size,c),d,p>),
        Embedding.point(Index.At(k)),rc,w1,j1,
        {Structural.contains_fiber_obj(n,Index.At(size),Candidate.realize(n,size,c),d,p,w1) ==
         Structural.contains_fiber_obj(n,Index.At(size),Candidate.realize(n,size,c),d,p,w2) : Index.At(size)},
        r1,c1 => e1 =>
      Structural.with_iso_rel(Unit,Unit,
        Structural.ContainsFiber<n,Index.At(size),Candidate.realize(n,size,c),d,p>,Index.At(k),
        Embedding.point(Structural.ContainsFiber<n,Index.At(size),Candidate.realize(n,size,c),d,p>),
        Embedding.point(Index.At(k)),rc,w2,j2,
        {Structural.contains_fiber_obj(n,Index.At(size),Candidate.realize(n,size,c),d,p,w1) ==
         Structural.contains_fiber_obj(n,Index.At(size),Candidate.realize(n,size,c),d,p,w2) : Index.At(size)},
        r2,c2 => e2 =>
        Equal.trans(Index.At(size),
          Structural.contains_fiber_obj(n,Index.At(size),Candidate.realize(n,size,c),d,p,w1),
          enum_true(size,row,j1),
          Structural.contains_fiber_obj(n,Index.At(size),Candidate.realize(n,size,c),d,p,w2),
          Structural.unwrap_iso_witness(contains_rel_pred(n,size,c,d,p,w1,j1),c1),
          Equal.trans(Index.At(size),enum_true(size,row,j1),enum_true(size,row,j2),
            Structural.contains_fiber_obj(n,Index.At(size),Candidate.realize(n,size,c),d,p,w2),
            Equal.cong(Index.At(k),Index.At(size),j => enum_true(size,row,j),j1,j2,same),
            Equal.sym(Index.At(size),
              Structural.contains_fiber_obj(n,Index.At(size),Candidate.realize(n,size,c),d,p,w2),
              enum_true(size,row,j2),
              Structural.unwrap_iso_witness(contains_rel_pred(n,size,c,d,p,w2,j2),c2))))))
  }

# [proof->req~clafer-finite-checker~1]
def contains_fiber_in_range_to(+n: Nat, +size: Nat, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), +p: Index.At(size), +r: Builtin.Range,
    bounds: Range.InRange(
      Structural.ContainsFiber<n,Index.At(size),Candidate.realize(n,size,c),d,p>,
      Index.At(size),
      Structural.contains_fiber_key(n,Index.At(size),Candidate.realize(n,size,c),d,p),r)) ->
    FiniteCount.CountInRange(r,contains_count(n,size,c,d,p)):
  FiniteCount.forward(
    Structural.ContainsFiber<n,Index.At(size),Candidate.realize(n,size,c),d,p>,
    Index.At(size),
    Structural.contains_fiber_key(n,Index.At(size),Candidate.realize(n,size,c),d,p),
    contains_count(n,size,c,d,p),r,
    contains_presentation(n,size,c,d,p),
    contains_presentation(n,size,c,d,p),bounds)

# [proof->req~clafer-finite-checker~1]
def contains_fiber_in_range_of(+n: Nat, +size: Nat, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), +p: Index.At(size), +r: Builtin.Range,
    cr: FiniteCount.CountInRange(r,contains_count(n,size,c,d,p))) ->
    Range.InRange(
      Structural.ContainsFiber<n,Index.At(size),Candidate.realize(n,size,c),d,p>,
      Index.At(size),
      Structural.contains_fiber_key(n,Index.At(size),Candidate.realize(n,size,c),d,p),r):
  FiniteCount.backward(
    Structural.ContainsFiber<n,Index.At(size),Candidate.realize(n,size,c),d,p>,
    Index.At(size),
    Structural.contains_fiber_key(n,Index.At(size),Candidate.realize(n,size,c),d,p),
    contains_count(n,size,c,d,p),r,
    contains_presentation(n,size,c,d,p),
    contains_presentation(n,size,c,d,p),cr)

# ============================================================================
# Section 4: ChildFiber Flags, Presentation & Range Bridge
# ============================================================================

# [impl->req~clafer-finite-checker~1]
def is_child_at(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), +p: Index.At(size), +x: Index.At(size), +e: Index.At(n)) -> Bool:
  Bool.and(Core.opt_idx_eq(n,Core.row_parent(n,m,e),Some{d}),Candidate.contains_bit(n,size,c,e,p,x))

def child_decls_flags(+k: Nat, +n: Nat, +size: Nat, +m: Core.Core<n>,
    +c: Candidate.Candidate<n,size>, +d: Index.At(n), +p: Index.At(size),
    +x: Index.At(size), +es: Finite.Vec(Index.At(n),k)) -> Finite.Vec(Bool,k):
  match k:
    case 0n: Unit{}
    case 1n+q:
      match es:
        case Finite.Cell{e,et}:
          Finite.Cell{is_child_at(n,size,m,c,d,p,x,e),child_decls_flags(q,n,size,m,c,d,p,x,et)}

def get_child_decls_flags(+k: Nat, +n: Nat, +size: Nat, +m: Core.Core<n>,
    +c: Candidate.Candidate<n,size>, +d: Index.At(n), +p: Index.At(size),
    +x: Index.At(size), +es: Finite.Vec(Index.At(n),k), +i: Index.At(k)) ->
    {Finite.get(Bool,k,child_decls_flags(k,n,size,m,c,d,p,x,es),i) ==
     is_child_at(n,size,m,c,d,p,x,Finite.get(Index.At(n),k,es,i)) : Bool}:
  match k:
    case 0n:
      Index.absurd(
        {Finite.get(Bool,0n,child_decls_flags(0n,n,size,m,c,d,p,x,es),i) ==
         is_child_at(n,size,m,c,d,p,x,Finite.get(Index.At(n),0n,es,i)) : Bool},i)
    case 1n+q:
      match es:
        case Finite.Cell{e,et}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{j}: get_child_decls_flags(q,n,size,m,c,d,p,x,et,j)

# [impl->req~clafer-finite-checker~1]
def is_child_obj(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), +p: Index.At(size), +x: Index.At(size)) -> Bool:
  Core.vec_any_true(n,child_decls_flags(n,n,size,m,c,d,p,x,Core.indices_vec(n)))

def child_flags_from(+k: Nat, +n: Nat, +size: Nat, +m: Core.Core<n>,
    +c: Candidate.Candidate<n,size>, +d: Index.At(n), +p: Index.At(size),
    +xs: Finite.Vec(Index.At(size),k)) -> Finite.Vec(Bool,k):
  match k:
    case 0n: Unit{}
    case 1n+q:
      match xs:
        case Finite.Cell{x,xt}:
          Finite.Cell{is_child_obj(n,size,m,c,d,p,x),child_flags_from(q,n,size,m,c,d,p,xt)}

def get_child_flags_from(+k: Nat, +n: Nat, +size: Nat, +m: Core.Core<n>,
    +c: Candidate.Candidate<n,size>, +d: Index.At(n), +p: Index.At(size),
    +xs: Finite.Vec(Index.At(size),k), +i: Index.At(k)) ->
    {Finite.get(Bool,k,child_flags_from(k,n,size,m,c,d,p,xs),i) ==
     is_child_obj(n,size,m,c,d,p,Finite.get(Index.At(size),k,xs,i)) : Bool}:
  match k:
    case 0n:
      Index.absurd(
        {Finite.get(Bool,0n,child_flags_from(0n,n,size,m,c,d,p,xs),i) ==
         is_child_obj(n,size,m,c,d,p,Finite.get(Index.At(size),0n,xs,i)) : Bool},i)
    case 1n+q:
      match xs:
        case Finite.Cell{x,xt}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{j}: get_child_flags_from(q,n,size,m,c,d,p,xt,j)

# [impl->req~clafer-finite-checker~1]
def child_flags(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), +p: Index.At(size)) -> Finite.Vec(Bool,size):
  child_flags_from(size,n,size,m,c,d,p,Core.indices_vec(size))

def get_child_flags(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), +p: Index.At(size), +x: Index.At(size)) ->
    {Finite.get(Bool,size,child_flags(n,size,m,c,d,p),x) ==
     is_child_obj(n,size,m,c,d,p,x) : Bool}:
  +xs: Finite.Vec(Index.At(size),size) = Core.indices_vec(size)
  Equal.trans(Bool,
    Finite.get(Bool,size,child_flags_from(size,n,size,m,c,d,p,xs),x),
    is_child_obj(n,size,m,c,d,p,Finite.get(Index.At(size),size,xs,x)),
    is_child_obj(n,size,m,c,d,p,x),
    get_child_flags_from(size,n,size,m,c,d,p,xs,x),
    Equal.cong(Index.At(size),Bool,z => is_child_obj(n,size,m,c,d,p,z),
      Finite.get(Index.At(size),size,xs,x),x,Core.get_indices_vec(size,x)))

# [impl->req~clafer-finite-checker~1]
def child_count(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), +p: Index.At(size)) -> Nat:
  count_true(size,child_flags(n,size,m,c,d,p))

def child_fiber_to_flag(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), +p: Index.At(size), +e: Index.At(n), +x: Index.At(size),
    is_c: {Core.row_parent(n,m,e) == Some{d} : Maybe<&2,Index.At(n)>},
    mem: Structural.InContains(n,Index.At(size),Candidate.realize(n,size,c),e,p,x)) ->
    {Finite.get(Bool,size,child_flags(n,size,m,c,d,p),x) == True{} : Bool}:
  +es: Finite.Vec(Index.At(n),n) = Core.indices_vec(n)
  +hbit: {is_child_at(n,size,m,c,d,p,x,e) == True{} : Bool} =
    Lookup.and_join(
      Core.opt_idx_eq(n,Core.row_parent(n,m,e),Some{d}),
      Candidate.contains_bit(n,size,c,e,p,x),
      Core.opt_idx_eq_complete(n,Core.row_parent(n,m,e),Some{d},is_c),
      Candidate.in_contains_to(n,size,c,e,p,x,mem))
  +hcell: {Finite.get(Bool,n,child_decls_flags(n,n,size,m,c,d,p,x,es),e) == True{} : Bool} =
    Equal.trans(Bool,
      Finite.get(Bool,n,child_decls_flags(n,n,size,m,c,d,p,x,es),e),
      is_child_at(n,size,m,c,d,p,x,Finite.get(Index.At(n),n,es,e)),True{},
      get_child_decls_flags(n,n,size,m,c,d,p,x,es,e),
      Equal.trans(Bool,
        is_child_at(n,size,m,c,d,p,x,Finite.get(Index.At(n),n,es,e)),
        is_child_at(n,size,m,c,d,p,x,e),True{},
        Equal.cong(Index.At(n),Bool,z => is_child_at(n,size,m,c,d,p,x,z),
          Finite.get(Index.At(n),n,es,e),e,Core.get_indices_vec(n,e)),
        hbit))
  +hobj: {is_child_obj(n,size,m,c,d,p,x) == True{} : Bool} =
    Core.vec_any_complete(n,child_decls_flags(n,n,size,m,c,d,p,x,es),e,hcell)
  Equal.trans(Bool,
    Finite.get(Bool,size,child_flags(n,size,m,c,d,p),x),
    is_child_obj(n,size,m,c,d,p,x),True{},
    get_child_flags(n,size,m,c,d,p,x),hobj)

def child_fiber_of_witness(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), +p: Index.At(size), +x: Index.At(size),
    wit: Core.VecGood<n,child_decls_flags(n,n,size,m,c,d,p,x,Core.indices_vec(n))>) ->
    (&w: Structural.ChildFiber<n,Index.At(size),m,Candidate.realize(n,size,c),d,p> ->
      {Structural.child_fiber_obj(n,Index.At(size),m,Candidate.realize(n,size,c),d,p,w) == x : Index.At(size)}):
  match wit:
    case Core.VecGood{i,hi}:
      +i: Index.At(n) = i
      +es: Finite.Vec(Index.At(n),n) = Core.indices_vec(n)
      +e: Index.At(n) = Finite.get(Index.At(n),n,es,i)
      +hbit: {is_child_at(n,size,m,c,d,p,x,e) == True{} : Bool} =
        Equal.trans(Bool,
          is_child_at(n,size,m,c,d,p,x,e),
          Finite.get(Bool,n,child_decls_flags(n,n,size,m,c,d,p,x,es),i),True{},
          Equal.sym(Bool,
            Finite.get(Bool,n,child_decls_flags(n,n,size,m,c,d,p,x,es),i),
            is_child_at(n,size,m,c,d,p,x,e),
            get_child_decls_flags(n,n,size,m,c,d,p,x,es,i)),
          hi)
      +is_c: {Core.row_parent(n,m,e) == Some{d} : Maybe<&2,Index.At(n)>} =
        Core.opt_idx_eq_sound(n,Core.row_parent(n,m,e),Some{d},
          Lookup.and_left(Core.opt_idx_eq(n,Core.row_parent(n,m,e),Some{d}),
            Candidate.contains_bit(n,size,c,e,p,x),hbit))
      +hcont: {Candidate.contains_bit(n,size,c,e,p,x) == True{} : Bool} =
        Lookup.and_right(Core.opt_idx_eq(n,Core.row_parent(n,m,e),Some{d}),
          Candidate.contains_bit(n,size,c,e,p,x),hbit)
      (Structural.ChildFiber{e,x,is_c,Candidate.in_contains_of(n,size,c,e,p,x,hcont)},{==})

def child_fiber_of_flag(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), +p: Index.At(size), +x: Index.At(size),
    hx: {Finite.get(Bool,size,child_flags(n,size,m,c,d,p),x) == True{} : Bool}) ->
    (&w: Structural.ChildFiber<n,Index.At(size),m,Candidate.realize(n,size,c),d,p> ->
      {Structural.child_fiber_obj(n,Index.At(size),m,Candidate.realize(n,size,c),d,p,w) == x : Index.At(size)}):
  +hobj: {is_child_obj(n,size,m,c,d,p,x) == True{} : Bool} =
    Equal.trans(Bool,is_child_obj(n,size,m,c,d,p,x),
      Finite.get(Bool,size,child_flags(n,size,m,c,d,p),x),True{},
      Equal.sym(Bool,Finite.get(Bool,size,child_flags(n,size,m,c,d,p),x),
        is_child_obj(n,size,m,c,d,p,x),get_child_flags(n,size,m,c,d,p,x)),
      hx)
  child_fiber_of_witness(n,size,m,c,d,p,x,
    Core.vec_any_witness(n,child_decls_flags(n,n,size,m,c,d,p,x,Core.indices_vec(n)),hobj))

def child_rel_pred(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), +p: Index.At(size),
    w: Structural.ChildFiber<n,Index.At(size),m,Candidate.realize(n,size,c),d,p>,
    j: Index.At(child_count(n,size,m,c,d,p))) -> Data:
  {Structural.child_fiber_obj(n,Index.At(size),m,Candidate.realize(n,size,c),d,p,w) ==
   enum_true(size,child_flags(n,size,m,c,d,p),j) : Index.At(size)}

def child_rel_code(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), +p: Index.At(size)) ->
    Iso.Code<Structural.ChildFiber<n,Index.At(size),m,Candidate.realize(n,size,c),d,p>,
      Index.At(child_count(n,size,m,c,d,p))>:
  Iso.Code{child_rel_pred(n,size,m,c,d,p)}

def child_forth_step(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), +p: Index.At(size), +q: Nat,
    +w: Structural.ChildFiber<n,Index.At(size),m,Candidate.realize(n,size,c),d,p>,
    +wt: Finite.Vec(Structural.ChildFiber<n,Index.At(size),m,Candidate.realize(n,size,c),d,p>,q),
    rec: Batch.ForwardAt(Unit,Unit,
      Structural.ChildFiber<n,Index.At(size),m,Candidate.realize(n,size,c),d,p>,
      Index.At(child_count(n,size,m,c,d,p)),
      Embedding.point(Structural.ChildFiber<n,Index.At(size),m,Candidate.realize(n,size,c),d,p>),
      Embedding.point(Index.At(child_count(n,size,m,c,d,p))),
      child_rel_code(n,size,m,c,d,p),q,wt)) ->
    Batch.ForwardAt(Unit,Unit,
      Structural.ChildFiber<n,Index.At(size),m,Candidate.realize(n,size,c),d,p>,
      Index.At(child_count(n,size,m,c,d,p)),
      Embedding.point(Structural.ChildFiber<n,Index.At(size),m,Candidate.realize(n,size,c),d,p>),
      Embedding.point(Index.At(child_count(n,size,m,c,d,p))),
      child_rel_code(n,size,m,c,d,p),1n+q,Finite.Cell{w,wt}):
  match rec:
    case (js,rels):
      Structural.with_child_fiber(n,Index.At(size),m,Candidate.realize(n,size,c),d,p,
        z => Batch.ForwardAt(Unit,Unit,
          Structural.ChildFiber<n,Index.At(size),m,Candidate.realize(n,size,c),d,p>,
          Index.At(child_count(n,size,m,c,d,p)),
          Embedding.point(Structural.ChildFiber<n,Index.At(size),m,Candidate.realize(n,size,c),d,p>),
          Embedding.point(Index.At(child_count(n,size,m,c,d,p))),
          child_rel_code(n,size,m,c,d,p),1n+q,Finite.Cell{z,wt}),
        w,
        e => x => is_c => mem => (
          +fl: Finite.Vec(Bool,size) = child_flags(n,size,m,c,d,p)
          +hx: {Finite.get(Bool,size,fl,x) == True{} : Bool} =
            child_fiber_to_flag(n,size,m,c,d,p,e,x,is_c,mem)
          +j: Index.At(child_count(n,size,m,c,d,p)) = pos_of_true(size,fl,x,hx)
          (Finite.Cell{j,js},
           Finite.Cell{
             Iso.Rel{
               Iso.Witness{Equal.sym(Index.At(size),enum_true(size,fl,j),x,enum_pos_roundtrip(size,fl,x,hx))},
               Ends.Ends{{==},{==}}},
             rels})
        ))

def child_forth(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), +p: Index.At(size), +len: Nat,
    +ws: Finite.Vec(Structural.ChildFiber<n,Index.At(size),m,Candidate.realize(n,size,c),d,p>,len)) ->
    Batch.ForwardAt(Unit,Unit,
      Structural.ChildFiber<n,Index.At(size),m,Candidate.realize(n,size,c),d,p>,
      Index.At(child_count(n,size,m,c,d,p)),
      Embedding.point(Structural.ChildFiber<n,Index.At(size),m,Candidate.realize(n,size,c),d,p>),
      Embedding.point(Index.At(child_count(n,size,m,c,d,p))),
      child_rel_code(n,size,m,c,d,p),len,ws):
  match len:
    case 0n: (Unit{},Unit{})
    case 1n+q:
      match ws:
        case Finite.Cell{w,wt}:
          child_forth_step(n,size,m,c,d,p,q,w,wt,child_forth(n,size,m,c,d,p,q,wt))

def child_back_use(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), +p: Index.At(size), +q: Nat,
    +j: Index.At(child_count(n,size,m,c,d,p)),
    +jt: Finite.Vec(Index.At(child_count(n,size,m,c,d,p)),q),
    built: &w: Structural.ChildFiber<n,Index.At(size),m,Candidate.realize(n,size,c),d,p> ->
      {Structural.child_fiber_obj(n,Index.At(size),m,Candidate.realize(n,size,c),d,p,w) ==
       enum_true(size,child_flags(n,size,m,c,d,p),j) : Index.At(size)},
    rec: Batch.BackwardAt(Unit,Unit,
      Structural.ChildFiber<n,Index.At(size),m,Candidate.realize(n,size,c),d,p>,
      Index.At(child_count(n,size,m,c,d,p)),
      Embedding.point(Structural.ChildFiber<n,Index.At(size),m,Candidate.realize(n,size,c),d,p>),
      Embedding.point(Index.At(child_count(n,size,m,c,d,p))),
      child_rel_code(n,size,m,c,d,p),q,jt)) ->
    Batch.BackwardAt(Unit,Unit,
      Structural.ChildFiber<n,Index.At(size),m,Candidate.realize(n,size,c),d,p>,
      Index.At(child_count(n,size,m,c,d,p)),
      Embedding.point(Structural.ChildFiber<n,Index.At(size),m,Candidate.realize(n,size,c),d,p>),
      Embedding.point(Index.At(child_count(n,size,m,c,d,p))),
      child_rel_code(n,size,m,c,d,p),1n+q,Finite.Cell{j,jt}):
  match built:
    case (+w,hw):
      match rec:
        case (ws,rels):
          (Finite.Cell{w,ws},
           Finite.Cell{Iso.Rel{Iso.Witness{hw},Ends.Ends{{==},{==}}},rels})

def child_back(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), +p: Index.At(size), +len: Nat,
    +js: Finite.Vec(Index.At(child_count(n,size,m,c,d,p)),len)) ->
    Batch.BackwardAt(Unit,Unit,
      Structural.ChildFiber<n,Index.At(size),m,Candidate.realize(n,size,c),d,p>,
      Index.At(child_count(n,size,m,c,d,p)),
      Embedding.point(Structural.ChildFiber<n,Index.At(size),m,Candidate.realize(n,size,c),d,p>),
      Embedding.point(Index.At(child_count(n,size,m,c,d,p))),
      child_rel_code(n,size,m,c,d,p),len,js):
  match len:
    case 0n: (Unit{},Unit{})
    case 1n+q:
      match js:
        case Finite.Cell{j,jt}:
          +fl: Finite.Vec(Bool,size) = child_flags(n,size,m,c,d,p)
          +x: Index.At(size) = enum_true(size,fl,j)
          child_back_use(n,size,m,c,d,p,q,j,jt,
            child_fiber_of_flag(n,size,m,c,d,p,x,enum_true_ok(size,fl,j)),
            child_back(n,size,m,c,d,p,q,jt))

# [proof->req~clafer-finite-checker~1]
def child_presentation(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), +p: Index.At(size)) ->
    FiniteCount.Presentation(
      Structural.ChildFiber<n,Index.At(size),m,Candidate.realize(n,size,c),d,p>,
      Index.At(size),
      Structural.child_fiber_key(n,Index.At(size),m,Candidate.realize(n,size,c),d,p),
      child_count(n,size,m,c,d,p)):
  +fl: Finite.Vec(Bool,size) = child_flags(n,size,m,c,d,p)
  +k: Nat = child_count(n,size,m,c,d,p)
  +rc: Iso.Code<Structural.ChildFiber<n,Index.At(size),m,Candidate.realize(n,size,c),d,p>,Index.At(k)> =
    child_rel_code(n,size,m,c,d,p)
  BatchedIso.Iso{
    rc,
    len => ws => child_forth(n,size,m,c,d,p,len,ws),
    len => js => child_back(n,size,m,c,d,p,len,js),
    w1 => w2 => j1 => j2 => same => r1 => r2 =>
      Structural.with_iso_rel(Unit,Unit,
        Structural.ChildFiber<n,Index.At(size),m,Candidate.realize(n,size,c),d,p>,Index.At(k),
        Embedding.point(Structural.ChildFiber<n,Index.At(size),m,Candidate.realize(n,size,c),d,p>),
        Embedding.point(Index.At(k)),rc,w1,j1,{j1 == j2 : Index.At(k)},r1,c1 => e1 =>
      Structural.with_iso_rel(Unit,Unit,
        Structural.ChildFiber<n,Index.At(size),m,Candidate.realize(n,size,c),d,p>,Index.At(k),
        Embedding.point(Structural.ChildFiber<n,Index.At(size),m,Candidate.realize(n,size,c),d,p>),
        Embedding.point(Index.At(k)),rc,w2,j2,{j1 == j2 : Index.At(k)},r2,c2 => e2 =>
        enum_true_injective(size,fl,j1,j2,
          Equal.trans(Index.At(size),enum_true(size,fl,j1),
            Structural.child_fiber_obj(n,Index.At(size),m,Candidate.realize(n,size,c),d,p,w1),
            enum_true(size,fl,j2),
            Equal.sym(Index.At(size),
              Structural.child_fiber_obj(n,Index.At(size),m,Candidate.realize(n,size,c),d,p,w1),
              enum_true(size,fl,j1),
              Structural.unwrap_iso_witness(child_rel_pred(n,size,m,c,d,p,w1,j1),c1)),
            Equal.trans(Index.At(size),
              Structural.child_fiber_obj(n,Index.At(size),m,Candidate.realize(n,size,c),d,p,w1),
              Structural.child_fiber_obj(n,Index.At(size),m,Candidate.realize(n,size,c),d,p,w2),
              enum_true(size,fl,j2),same,
              Structural.unwrap_iso_witness(child_rel_pred(n,size,m,c,d,p,w2,j2),c2)))))),
    w1 => w2 => j1 => j2 => same => r1 => r2 =>
      Structural.with_iso_rel(Unit,Unit,
        Structural.ChildFiber<n,Index.At(size),m,Candidate.realize(n,size,c),d,p>,Index.At(k),
        Embedding.point(Structural.ChildFiber<n,Index.At(size),m,Candidate.realize(n,size,c),d,p>),
        Embedding.point(Index.At(k)),rc,w1,j1,
        {Structural.child_fiber_obj(n,Index.At(size),m,Candidate.realize(n,size,c),d,p,w1) ==
         Structural.child_fiber_obj(n,Index.At(size),m,Candidate.realize(n,size,c),d,p,w2) : Index.At(size)},
        r1,c1 => e1 =>
      Structural.with_iso_rel(Unit,Unit,
        Structural.ChildFiber<n,Index.At(size),m,Candidate.realize(n,size,c),d,p>,Index.At(k),
        Embedding.point(Structural.ChildFiber<n,Index.At(size),m,Candidate.realize(n,size,c),d,p>),
        Embedding.point(Index.At(k)),rc,w2,j2,
        {Structural.child_fiber_obj(n,Index.At(size),m,Candidate.realize(n,size,c),d,p,w1) ==
         Structural.child_fiber_obj(n,Index.At(size),m,Candidate.realize(n,size,c),d,p,w2) : Index.At(size)},
        r2,c2 => e2 =>
        Equal.trans(Index.At(size),
          Structural.child_fiber_obj(n,Index.At(size),m,Candidate.realize(n,size,c),d,p,w1),
          enum_true(size,fl,j1),
          Structural.child_fiber_obj(n,Index.At(size),m,Candidate.realize(n,size,c),d,p,w2),
          Structural.unwrap_iso_witness(child_rel_pred(n,size,m,c,d,p,w1,j1),c1),
          Equal.trans(Index.At(size),enum_true(size,fl,j1),enum_true(size,fl,j2),
            Structural.child_fiber_obj(n,Index.At(size),m,Candidate.realize(n,size,c),d,p,w2),
            Equal.cong(Index.At(k),Index.At(size),j => enum_true(size,fl,j),j1,j2,same),
            Equal.sym(Index.At(size),
              Structural.child_fiber_obj(n,Index.At(size),m,Candidate.realize(n,size,c),d,p,w2),
              enum_true(size,fl,j2),
              Structural.unwrap_iso_witness(child_rel_pred(n,size,m,c,d,p,w2,j2),c2))))))
  }

# [proof->req~clafer-finite-checker~1]
def child_fiber_in_range_to(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), +p: Index.At(size), +r: Builtin.Range,
    bounds: Range.InRange(
      Structural.ChildFiber<n,Index.At(size),m,Candidate.realize(n,size,c),d,p>,
      Index.At(size),
      Structural.child_fiber_key(n,Index.At(size),m,Candidate.realize(n,size,c),d,p),r)) ->
    FiniteCount.CountInRange(r,child_count(n,size,m,c,d,p)):
  FiniteCount.forward(
    Structural.ChildFiber<n,Index.At(size),m,Candidate.realize(n,size,c),d,p>,
    Index.At(size),
    Structural.child_fiber_key(n,Index.At(size),m,Candidate.realize(n,size,c),d,p),
    child_count(n,size,m,c,d,p),r,
    child_presentation(n,size,m,c,d,p),
    child_presentation(n,size,m,c,d,p),bounds)

# [proof->req~clafer-finite-checker~1]
def child_fiber_in_range_of(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), +p: Index.At(size), +r: Builtin.Range,
    cr: FiniteCount.CountInRange(r,child_count(n,size,m,c,d,p))) ->
    Range.InRange(
      Structural.ChildFiber<n,Index.At(size),m,Candidate.realize(n,size,c),d,p>,
      Index.At(size),
      Structural.child_fiber_key(n,Index.At(size),m,Candidate.realize(n,size,c),d,p),r):
  FiniteCount.backward(
    Structural.ChildFiber<n,Index.At(size),m,Candidate.realize(n,size,c),d,p>,
    Index.At(size),
    Structural.child_fiber_key(n,Index.At(size),m,Candidate.realize(n,size,c),d,p),
    child_count(n,size,m,c,d,p),r,
    child_presentation(n,size,m,c,d,p),
    child_presentation(n,size,m,c,d,p),cr)
