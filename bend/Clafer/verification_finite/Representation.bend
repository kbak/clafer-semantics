import Base
import ./Candidate.bend as Candidate
import ./Count.bend as Count
import ./Checker.bend as Checker
import ./Correctness.bend as Correctness
import ../structural_semantics/Core.bend as Core
import ../structural_semantics/Structural.bend as Structural
import ../structural_semantics/Bridge.bend as Bridge
import ../structural_semantics/Normalization.bend as Normalization
import ../compile_structure/Lookup.bend as Lookup
import ../compile_structure/DecideWF.bend as DecideWF
import ../mcs_family/Occurrence.bend as FamOcc
import ../mcs_family/Reference.bend as FamilyRef
import ../syntax/Data.bend as Syntax
import ../../FormalCD/canonical_restrictions/Choice.bend as Choice
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/admitted/Span.bend as Ends
import ../../DPGraph/isomorphism/Iso.bend as Iso
import ../../DPGraph/multiplicity/Batch.bend as Batch
import ../../DPGraph/multiplicity/Embedding.bend as Embedding
import ../../DPGraph/multiplicity/Finite.bend as Finite
import ../../DPGraph/multiplicity/Range.bend as Range
import ../../DPGraph/navigation/FiniteCount.bend as FiniteCount
import ../../DPGraph/navigation/FiniteEmbedding.bend as FiniteEmbedding
import ../../DPGraph/navigation/FiniteOrder.bend as Order
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Builtin

# SoSyM §6.1–6.2; Clafer.Verification.Representation (encode, realize_encode,
# representable, finite_model_representable):
# Constructive encoding of finite decidable relational configurations into
# Candidate<n, size>, extent equivalence between realize(encode) and rename,
# satisfaction representability in both directions, and whole-model finite
# representability composing Normalization.normalize_satisfies with
# Correctness.checks_complete. All proofs target Checker.check_occ so
# single-site mutation of Checker.check leaves this proof module valid.

# ============================================================================
# Section 1: Configuration Extent Equivalence, Decidable Tables & Encoding
# ============================================================================

# [impl->req~clafer-structural-satisfaction~1]
type ConfigEquiv<-n: Nat, -V: Data,
    -s1: Structural.Configuration<n,V>, -s2: Structural.Configuration<n,V>> is Type:
  ConfigEquiv{
    +root_eq: {Structural.config_root(n,V,s1) == Structural.config_root(n,V,s2) : V},
    head_to: @+d: Index.At(n) -> @+x: V ->
      Structural.InHead(n,V,s1,d,x) -> Structural.InHead(n,V,s2,d,x),
    head_of: @+d: Index.At(n) -> @+x: V ->
      Structural.InHead(n,V,s2,d,x) -> Structural.InHead(n,V,s1,d,x),
    contains_to: @+d: Index.At(n) -> @+p: V -> @+x: V ->
      Structural.InContains(n,V,s1,d,p,x) -> Structural.InContains(n,V,s2,d,p,x),
    contains_of: @+d: Index.At(n) -> @+p: V -> @+x: V ->
      Structural.InContains(n,V,s2,d,p,x) -> Structural.InContains(n,V,s1,d,p,x),
    deref_to: @+d: Index.At(n) -> @+x: V -> @+t: V ->
      Structural.InDeref(n,V,s1,d,x,t) -> Structural.InDeref(n,V,s2,d,x,t),
    deref_of: @+d: Index.At(n) -> @+x: V -> @+t: V ->
      Structural.InDeref(n,V,s2,d,x,t) -> Structural.InDeref(n,V,s1,d,x,t)
  }

# Pure copyable Data boolean tables for encoding a finite configuration.
# [impl->req~clafer-structural-satisfaction~1]
type DecidableTables<+n: Nat, +size: Nat> is Data:
  DecidableTables{
    +head: Finite.Vec(Finite.Vec(Bool,size),n),
    +contains: Finite.Vec(Finite.Vec(Finite.Vec(Bool,size),size),n),
    +deref: Finite.Vec(Finite.Vec(Finite.Vec(Bool,size),size),n)
  }

def tables_head(+n: Nat, +size: Nat, +tables: DecidableTables<n,size>) ->
    Finite.Vec(Finite.Vec(Bool,size),n):
  match tables:
    case DecidableTables{h,cn,dr}: h

def tables_contains(+n: Nat, +size: Nat, +tables: DecidableTables<n,size>) ->
    Finite.Vec(Finite.Vec(Finite.Vec(Bool,size),size),n):
  match tables:
    case DecidableTables{h,cn,dr}: cn

def tables_deref(+n: Nat, +size: Nat, +tables: DecidableTables<n,size>) ->
    Finite.Vec(Finite.Vec(Finite.Vec(Bool,size),size),n):
  match tables:
    case DecidableTables{h,cn,dr}: dr

# [impl->req~clafer-structural-satisfaction~1]
def encode(+n: Nat, +size: Nat, +root_v: Index.At(size),
    +tables: DecidableTables<n,size>) -> Candidate.Candidate<n,size>:
  Candidate.Candidate{
    root_v,
    tables_head(n,size,tables),
    tables_contains(n,size,tables),
    tables_deref(n,size,tables)
  }

# Batched membership query records for affine-safe multi-element transport.
type HeadQuery<-n: Nat, -size: Nat, -c: Candidate.Candidate<n,size>> is Data:
  HeadQuery{
    +decl: Index.At(n),
    +obj: Index.At(size),
    +ok: {Candidate.head_bit(n,size,c,decl,obj) == True{} : Bool}
  }

def VecHeadWit(-n: Nat, -size: Nat, -U: Data, -s: Structural.Configuration<n,U>,
    -bij: Structural.AmbientBijection<U,Index.At(size)>, -root_v: Index.At(size),
    -c: Candidate.Candidate<n,size>, len: Nat, qs: Finite.Vec(HeadQuery<n,size,c>,len)) -> Data:
  match len:
    case 0n: Unit
    case 1n+p:
      match qs:
        case Finite.Cell{HeadQuery{d,x,ok},qt}:
          Finite.Cell<
            Structural.InHead(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,x),
            VecHeadWit(n,size,U,s,bij,root_v,c,p,qt)>

def BatchHeadTo(-n: Nat, -size: Nat, -U: Data, -s: Structural.Configuration<n,U>,
    -bij: Structural.AmbientBijection<U,Index.At(size)>, -root_v: Index.At(size),
    -c: Candidate.Candidate<n,size>) -> Type:
  @+len: Nat -> @+qs: Finite.Vec(HeadQuery<n,size,c>,len) ->
    VecHeadWit(n,size,U,s,bij,root_v,c,len,qs)

type ContainsQuery<-n: Nat, -size: Nat, -c: Candidate.Candidate<n,size>> is Data:
  ContainsQuery{
    +decl: Index.At(n),
    +par: Index.At(size),
    +obj: Index.At(size),
    +ok: {Candidate.contains_bit(n,size,c,decl,par,obj) == True{} : Bool}
  }

def VecContainsWit(-n: Nat, -size: Nat, -U: Data, -s: Structural.Configuration<n,U>,
    -bij: Structural.AmbientBijection<U,Index.At(size)>, -root_v: Index.At(size),
    -c: Candidate.Candidate<n,size>, len: Nat, qs: Finite.Vec(ContainsQuery<n,size,c>,len)) -> Data:
  match len:
    case 0n: Unit
    case 1n+p:
      match qs:
        case Finite.Cell{ContainsQuery{d,par,x,ok},qt}:
          Finite.Cell<
            Structural.InContains(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,par,x),
            VecContainsWit(n,size,U,s,bij,root_v,c,p,qt)>

def BatchContainsTo(-n: Nat, -size: Nat, -U: Data, -s: Structural.Configuration<n,U>,
    -bij: Structural.AmbientBijection<U,Index.At(size)>, -root_v: Index.At(size),
    -c: Candidate.Candidate<n,size>) -> Type:
  @+len: Nat -> @+qs: Finite.Vec(ContainsQuery<n,size,c>,len) ->
    VecContainsWit(n,size,U,s,bij,root_v,c,len,qs)

type DerefQuery<-n: Nat, -size: Nat, -c: Candidate.Candidate<n,size>> is Data:
  DerefQuery{
    +decl: Index.At(n),
    +obj: Index.At(size),
    +tgt: Index.At(size),
    +ok: {Candidate.deref_bit(n,size,c,decl,obj,tgt) == True{} : Bool}
  }

def VecDerefWit(-n: Nat, -size: Nat, -U: Data, -s: Structural.Configuration<n,U>,
    -bij: Structural.AmbientBijection<U,Index.At(size)>, -root_v: Index.At(size),
    -c: Candidate.Candidate<n,size>, len: Nat, qs: Finite.Vec(DerefQuery<n,size,c>,len)) -> Data:
  match len:
    case 0n: Unit
    case 1n+p:
      match qs:
        case Finite.Cell{DerefQuery{d,x,t,ok},qt}:
          Finite.Cell<
            Structural.InDeref(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,x,t),
            VecDerefWit(n,size,U,s,bij,root_v,c,p,qt)>

def BatchDerefTo(-n: Nat, -size: Nat, -U: Data, -s: Structural.Configuration<n,U>,
    -bij: Structural.AmbientBijection<U,Index.At(size)>, -root_v: Index.At(size),
    -c: Candidate.Candidate<n,size>) -> Type:
  @+len: Nat -> @+qs: Finite.Vec(DerefQuery<n,size,c>,len) ->
    VecDerefWit(n,size,U,s,bij,root_v,c,len,qs)

def HeadOf(-n: Nat, -size: Nat, -U: Data, -s: Structural.Configuration<n,U>,
    -bij: Structural.AmbientBijection<U,Index.At(size)>, -root_v: Index.At(size),
    -c: Candidate.Candidate<n,size>) -> Type:
  @+d: Index.At(n) -> @+x: Index.At(size) ->
    Structural.InHead(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,x) ->
    {Candidate.head_bit(n,size,c,d,x) == True{} : Bool}

def ContainsOf(-n: Nat, -size: Nat, -U: Data, -s: Structural.Configuration<n,U>,
    -bij: Structural.AmbientBijection<U,Index.At(size)>, -root_v: Index.At(size),
    -c: Candidate.Candidate<n,size>) -> Type:
  @+d: Index.At(n) -> @+p: Index.At(size) -> @+x: Index.At(size) ->
    Structural.InContains(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p,x) ->
    {Candidate.contains_bit(n,size,c,d,p,x) == True{} : Bool}

def DerefOf(-n: Nat, -size: Nat, -U: Data, -s: Structural.Configuration<n,U>,
    -bij: Structural.AmbientBijection<U,Index.At(size)>, -root_v: Index.At(size),
    -c: Candidate.Candidate<n,size>) -> Type:
  @+d: Index.At(n) -> @+x: Index.At(size) -> @+t: Index.At(size) ->
    Structural.InDeref(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,x,t) ->
    {Candidate.deref_bit(n,size,c,d,x,t) == True{} : Bool}

# [impl->req~clafer-structural-satisfaction~1]
type DecidableConfig<-n: Nat, -size: Nat, -U: Data, -s: Structural.Configuration<n,U>,
    -bij: Structural.AmbientBijection<U,Index.At(size)>, -root_v: Index.At(size),
    -tables: DecidableTables<n,size>> is Type:
  DecidableConfig{
    head_to: BatchHeadTo(n,size,U,s,bij,root_v,encode(n,size,root_v,tables)),
    head_of: HeadOf(n,size,U,s,bij,root_v,encode(n,size,root_v,tables)),
    contains_to: BatchContainsTo(n,size,U,s,bij,root_v,encode(n,size,root_v,tables)),
    contains_of: ContainsOf(n,size,U,s,bij,root_v,encode(n,size,root_v,tables)),
    deref_to: BatchDerefTo(n,size,U,s,bij,root_v,encode(n,size,root_v,tables)),
    deref_of: DerefOf(n,size,U,s,bij,root_v,encode(n,size,root_v,tables))
  }

# Batch projection helpers (1-element and 2-element extraction).
def batch_head_one_use(-n: Nat, -size: Nat, -U: Data, -s: Structural.Configuration<n,U>,
    -bij: Structural.AmbientBijection<U,Index.At(size)>, -root_v: Index.At(size),
    -c: Candidate.Candidate<n,size>, -d: Index.At(n), -x: Index.At(size),
    res: Finite.Cell<
      Structural.InHead(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,x),Unit>) ->
    Structural.InHead(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,x):
  match res:
    case Finite.Cell{w,Unit{}}: w

def batch_head_one(+n: Nat, +size: Nat, -U: Data, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +c: Candidate.Candidate<n,size>,
    hto: BatchHeadTo(n,size,U,s,bij,root_v,c),
    +d: Index.At(n), +x: Index.At(size), +ok: {Candidate.head_bit(n,size,c,d,x) == True{} : Bool}) ->
    Structural.InHead(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,x):
  batch_head_one_use(n,size,U,s,bij,root_v,c,d,x,
    hto(1n,Finite.Cell{HeadQuery{d,x,ok},Unit{}}))

def batch_head_two_use(-n: Nat, -size: Nat, -U: Data, -s: Structural.Configuration<n,U>,
    -bij: Structural.AmbientBijection<U,Index.At(size)>, -root_v: Index.At(size),
    -c: Candidate.Candidate<n,size>,
    -d1: Index.At(n), -x1: Index.At(size), -d2: Index.At(n), -x2: Index.At(size),
    res: Finite.Cell<
      Structural.InHead(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d1,x1),
      Finite.Cell<
        Structural.InHead(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d2,x2),Unit>>) ->
    Finite.Cell<
      Structural.InHead(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d1,x1),
      Structural.InHead(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d2,x2)>:
  match res:
    case Finite.Cell{w1,Finite.Cell{w2,Unit{}}}: Finite.Cell{w1,w2}

def batch_head_two(+n: Nat, +size: Nat, -U: Data, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +c: Candidate.Candidate<n,size>,
    hto: BatchHeadTo(n,size,U,s,bij,root_v,c),
    +d1: Index.At(n), +x1: Index.At(size), +ok1: {Candidate.head_bit(n,size,c,d1,x1) == True{} : Bool},
    +d2: Index.At(n), +x2: Index.At(size), +ok2: {Candidate.head_bit(n,size,c,d2,x2) == True{} : Bool}) ->
    Finite.Cell<
      Structural.InHead(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d1,x1),
      Structural.InHead(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d2,x2)>:
  batch_head_two_use(n,size,U,s,bij,root_v,c,d1,x1,d2,x2,
    hto(2n,Finite.Cell{HeadQuery{d1,x1,ok1},Finite.Cell{HeadQuery{d2,x2,ok2},Unit{}}}))

def batch_contains_one_use(-n: Nat, -size: Nat, -U: Data, -s: Structural.Configuration<n,U>,
    -bij: Structural.AmbientBijection<U,Index.At(size)>, -root_v: Index.At(size),
    -c: Candidate.Candidate<n,size>, -d: Index.At(n), -p: Index.At(size), -x: Index.At(size),
    res: Finite.Cell<
      Structural.InContains(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p,x),Unit>) ->
    Structural.InContains(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p,x):
  match res:
    case Finite.Cell{w,Unit{}}: w

def batch_contains_one(+n: Nat, +size: Nat, -U: Data, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +c: Candidate.Candidate<n,size>,
    cto: BatchContainsTo(n,size,U,s,bij,root_v,c),
    +d: Index.At(n), +p: Index.At(size), +x: Index.At(size),
    +ok: {Candidate.contains_bit(n,size,c,d,p,x) == True{} : Bool}) ->
    Structural.InContains(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p,x):
  batch_contains_one_use(n,size,U,s,bij,root_v,c,d,p,x,
    cto(1n,Finite.Cell{ContainsQuery{d,p,x,ok},Unit{}}))

def batch_contains_two_use(-n: Nat, -size: Nat, -U: Data, -s: Structural.Configuration<n,U>,
    -bij: Structural.AmbientBijection<U,Index.At(size)>, -root_v: Index.At(size),
    -c: Candidate.Candidate<n,size>,
    -d1: Index.At(n), -p1: Index.At(size), -x1: Index.At(size),
    -d2: Index.At(n), -p2: Index.At(size), -x2: Index.At(size),
    res: Finite.Cell<
      Structural.InContains(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d1,p1,x1),
      Finite.Cell<
        Structural.InContains(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d2,p2,x2),Unit>>) ->
    Finite.Cell<
      Structural.InContains(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d1,p1,x1),
      Structural.InContains(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d2,p2,x2)>:
  match res:
    case Finite.Cell{w1,Finite.Cell{w2,Unit{}}}: Finite.Cell{w1,w2}

def batch_contains_two(+n: Nat, +size: Nat, -U: Data, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +c: Candidate.Candidate<n,size>,
    cto: BatchContainsTo(n,size,U,s,bij,root_v,c),
    +d1: Index.At(n), +p1: Index.At(size), +x1: Index.At(size),
    +ok1: {Candidate.contains_bit(n,size,c,d1,p1,x1) == True{} : Bool},
    +d2: Index.At(n), +p2: Index.At(size), +x2: Index.At(size),
    +ok2: {Candidate.contains_bit(n,size,c,d2,p2,x2) == True{} : Bool}) ->
    Finite.Cell<
      Structural.InContains(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d1,p1,x1),
      Structural.InContains(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d2,p2,x2)>:
  batch_contains_two_use(n,size,U,s,bij,root_v,c,d1,p1,x1,d2,p2,x2,
    cto(2n,Finite.Cell{ContainsQuery{d1,p1,x1,ok1},Finite.Cell{ContainsQuery{d2,p2,x2,ok2},Unit{}}}))

def batch_deref_one_use(-n: Nat, -size: Nat, -U: Data, -s: Structural.Configuration<n,U>,
    -bij: Structural.AmbientBijection<U,Index.At(size)>, -root_v: Index.At(size),
    -c: Candidate.Candidate<n,size>, -d: Index.At(n), -x: Index.At(size), -t: Index.At(size),
    res: Finite.Cell<
      Structural.InDeref(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,x,t),Unit>) ->
    Structural.InDeref(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,x,t):
  match res:
    case Finite.Cell{w,Unit{}}: w

def batch_deref_one(+n: Nat, +size: Nat, -U: Data, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +c: Candidate.Candidate<n,size>,
    dto: BatchDerefTo(n,size,U,s,bij,root_v,c),
    +d: Index.At(n), +x: Index.At(size), +t: Index.At(size),
    +ok: {Candidate.deref_bit(n,size,c,d,x,t) == True{} : Bool}) ->
    Structural.InDeref(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,x,t):
  batch_deref_one_use(n,size,U,s,bij,root_v,c,d,x,t,
    dto(1n,Finite.Cell{DerefQuery{d,x,t,ok},Unit{}}))

def batch_deref_two_use(-n: Nat, -size: Nat, -U: Data, -s: Structural.Configuration<n,U>,
    -bij: Structural.AmbientBijection<U,Index.At(size)>, -root_v: Index.At(size),
    -c: Candidate.Candidate<n,size>,
    -d1: Index.At(n), -x1: Index.At(size), -t1: Index.At(size),
    -d2: Index.At(n), -x2: Index.At(size), -t2: Index.At(size),
    res: Finite.Cell<
      Structural.InDeref(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d1,x1,t1),
      Finite.Cell<
        Structural.InDeref(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d2,x2,t2),Unit>>) ->
    Finite.Cell<
      Structural.InDeref(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d1,x1,t1),
      Structural.InDeref(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d2,x2,t2)>:
  match res:
    case Finite.Cell{w1,Finite.Cell{w2,Unit{}}}: Finite.Cell{w1,w2}

def batch_deref_two(+n: Nat, +size: Nat, -U: Data, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +c: Candidate.Candidate<n,size>,
    dto: BatchDerefTo(n,size,U,s,bij,root_v,c),
    +d1: Index.At(n), +x1: Index.At(size), +t1: Index.At(size),
    +ok1: {Candidate.deref_bit(n,size,c,d1,x1,t1) == True{} : Bool},
    +d2: Index.At(n), +x2: Index.At(size), +t2: Index.At(size),
    +ok2: {Candidate.deref_bit(n,size,c,d2,x2,t2) == True{} : Bool}) ->
    Finite.Cell<
      Structural.InDeref(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d1,x1,t1),
      Structural.InDeref(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d2,x2,t2)>:
  batch_deref_two_use(n,size,U,s,bij,root_v,c,d1,x1,t1,d2,x2,t2,
    dto(2n,Finite.Cell{DerefQuery{d1,x1,t1,ok1},Finite.Cell{DerefQuery{d2,x2,t2,ok2},Unit{}}}))

# [proof->req~clafer-structural-satisfaction~1]
def realize_encode_equiv(+n: Nat, +size: Nat, -U: Data,
    +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>,
    +root_v: Index.At(size),
    +tables: DecidableTables<n,size>,
    dec: DecidableConfig<n,size,U,s,bij,root_v,tables>) ->
    ConfigEquiv<n,Index.At(size),
      Candidate.realize(n,size,encode(n,size,root_v,tables)),
      Structural.rename(n,U,Index.At(size),s,bij,root_v)>:
  match dec:
    case DecidableConfig{hto,hof,cto,cof,dto,dof}:
      +c: Candidate.Candidate<n,size> = encode(n,size,root_v,tables)
      ConfigEquiv{
        {==},
        d => x => mem => batch_head_one(n,size,U,s,bij,root_v,c,hto,d,x,Candidate.in_head_to(n,size,c,d,x,mem)),
        d => x => mem => Candidate.in_head_of(n,size,c,d,x,hof(d,x,mem)),
        d => p => x => mem =>
          batch_contains_one(n,size,U,s,bij,root_v,c,cto,d,p,x,Candidate.in_contains_to(n,size,c,d,p,x,mem)),
        d => p => x => mem => Candidate.in_contains_of(n,size,c,d,p,x,cof(d,p,x,mem)),
        d => x => t => mem =>
          batch_deref_one(n,size,U,s,bij,root_v,c,dto,d,x,t,Candidate.in_deref_to(n,size,c,d,x,t,mem)),
        d => x => t => mem => Candidate.in_deref_of(n,size,c,d,x,t,dof(d,x,t,mem))
      }

# ============================================================================
# Section 2: Fiber Cardinal Embeddings Between Index.At(k) and Renamed Fibers
# ============================================================================

# --- ContainsFiber <-> Index.At(contains_count) ---
def cf_to_idx_pred(+n: Nat, +size: Nat, -U: Data, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +c: Candidate.Candidate<n,size>, +d: Index.At(n), +p: Index.At(size),
    w: Structural.ContainsFiber<n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>,
    j: Index.At(Count.contains_count(n,size,c,d,p))) -> Data:
  {Structural.contains_fiber_obj(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p,w) ==
   Count.enum_true(size,Candidate.contains_row(n,size,c,d,p),j) : Index.At(size)}

def cf_to_idx_code(+n: Nat, +size: Nat, -U: Data, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +c: Candidate.Candidate<n,size>, +d: Index.At(n), +p: Index.At(size)) ->
    Iso.Code<Structural.ContainsFiber<n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>,
      Index.At(Count.contains_count(n,size,c,d,p))>:
  Iso.Code{cf_to_idx_pred(n,size,U,s,bij,root_v,c,d,p)}

def cf_to_idx_cons(+n: Nat, +size: Nat, -U: Data, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +c: Candidate.Candidate<n,size>, +d: Index.At(n), +p: Index.At(size), +q: Nat,
    +x: Index.At(size),
    +mem: Structural.InContains(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p,x),
    +wt: Finite.Vec(Structural.ContainsFiber<n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>,q),
    +j: Index.At(Count.contains_count(n,size,c,d,p)),
    heq: {x == Count.enum_true(size,Candidate.contains_row(n,size,c,d,p),j) : Index.At(size)},
    rec: Batch.ForwardAt(Unit,Unit,
      Structural.ContainsFiber<n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>,
      Index.At(Count.contains_count(n,size,c,d,p)),
      Embedding.point(Structural.ContainsFiber<n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>),
      Embedding.point(Index.At(Count.contains_count(n,size,c,d,p))),
      cf_to_idx_code(n,size,U,s,bij,root_v,c,d,p),q,wt)) ->
    Batch.ForwardAt(Unit,Unit,
      Structural.ContainsFiber<n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>,
      Index.At(Count.contains_count(n,size,c,d,p)),
      Embedding.point(Structural.ContainsFiber<n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>),
      Embedding.point(Index.At(Count.contains_count(n,size,c,d,p))),
      cf_to_idx_code(n,size,U,s,bij,root_v,c,d,p),1n+q,Finite.Cell{Structural.ContainsFiber{x,mem},wt}):
  match rec:
    case (js,rels):
      (Finite.Cell{j,js},
       Finite.Cell{Iso.Rel{Iso.Witness{heq},Ends.Ends{{==},{==}}},rels})

def cf_to_idx_decide(+n: Nat, +size: Nat, -U: Data, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +c: Candidate.Candidate<n,size>, +d: Index.At(n), +p: Index.At(size), +q: Nat,
    +x: Index.At(size),
    +mem: Structural.InContains(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p,x),
    +wt: Finite.Vec(Structural.ContainsFiber<n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>,q),
    +b: Bool, hb: {Candidate.contains_bit(n,size,c,d,p,x) == b : Bool},
    cof: ContainsOf(n,size,U,s,bij,root_v,c),
    rec: ContainsOf(n,size,U,s,bij,root_v,c) ->
      Batch.ForwardAt(Unit,Unit,
        Structural.ContainsFiber<n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>,
        Index.At(Count.contains_count(n,size,c,d,p)),
        Embedding.point(Structural.ContainsFiber<n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>),
        Embedding.point(Index.At(Count.contains_count(n,size,c,d,p))),
        cf_to_idx_code(n,size,U,s,bij,root_v,c,d,p),q,wt)) ->
    Batch.ForwardAt(Unit,Unit,
      Structural.ContainsFiber<n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>,
      Index.At(Count.contains_count(n,size,c,d,p)),
      Embedding.point(Structural.ContainsFiber<n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>),
      Embedding.point(Index.At(Count.contains_count(n,size,c,d,p))),
      cf_to_idx_code(n,size,U,s,bij,root_v,c,d,p),1n+q,Finite.Cell{Structural.ContainsFiber{x,mem},wt}):
  match b:
    case True{}:
      +row: Finite.Vec(Bool,size) = Candidate.contains_row(n,size,c,d,p)
      +hb: {Finite.get(Bool,size,row,x) == True{} : Bool} = hb
      +j: Index.At(Count.contains_count(n,size,c,d,p)) = Count.pos_of_true(size,row,x,hb)
      cf_to_idx_cons(n,size,U,s,bij,root_v,c,d,p,q,x,mem,wt,j,
        Equal.sym(Index.At(size),Count.enum_true(size,row,j),x,Count.enum_pos_roundtrip(size,row,x,hb)),
        rec(cof))
    case False{}:
      Index.absurd(
        Batch.ForwardAt(Unit,Unit,
          Structural.ContainsFiber<n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>,
          Index.At(Count.contains_count(n,size,c,d,p)),
          Embedding.point(Structural.ContainsFiber<n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>),
          Embedding.point(Index.At(Count.contains_count(n,size,c,d,p))),
          cf_to_idx_code(n,size,U,s,bij,root_v,c,d,p),1n+q,Finite.Cell{Structural.ContainsFiber{x,mem},wt}),
        Correctness.false_absurd(Candidate.contains_bit(n,size,c,d,p,x),hb,cof(d,p,x,mem)))

def cf_to_idx_batch(+n: Nat, +size: Nat, -U: Data, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +c: Candidate.Candidate<n,size>, +d: Index.At(n), +p: Index.At(size),
    +len: Nat,
    +ws: Finite.Vec(Structural.ContainsFiber<n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>,len),
    cof: ContainsOf(n,size,U,s,bij,root_v,c)) ->
    Batch.ForwardAt(Unit,Unit,
      Structural.ContainsFiber<n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>,
      Index.At(Count.contains_count(n,size,c,d,p)),
      Embedding.point(Structural.ContainsFiber<n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>),
      Embedding.point(Index.At(Count.contains_count(n,size,c,d,p))),
      cf_to_idx_code(n,size,U,s,bij,root_v,c,d,p),len,ws):
  match len:
    case 0n: (Unit{},Unit{})
    case 1n+q:
      match ws:
        case Finite.Cell{w,wt}:
          Structural.with_contains_fiber(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p,
            z => ContainsOf(n,size,U,s,bij,root_v,c) ->
              Batch.ForwardAt(Unit,Unit,
                Structural.ContainsFiber<n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>,
                Index.At(Count.contains_count(n,size,c,d,p)),
                Embedding.point(Structural.ContainsFiber<n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>),
                Embedding.point(Index.At(Count.contains_count(n,size,c,d,p))),
                cf_to_idx_code(n,size,U,s,bij,root_v,c,d,p),1n+q,Finite.Cell{z,wt}),
            w,
            x => mem => cof2 =>
              cf_to_idx_decide(n,size,U,s,bij,root_v,c,d,p,q,x,mem,wt,
                Candidate.contains_bit(n,size,c,d,p,x),{==},cof2,
                cof3 => cf_to_idx_batch(n,size,U,s,bij,root_v,c,d,p,q,wt,cof3)))(cof)

def cf_to_idx_emb(+n: Nat, +size: Nat, -U: Data, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +c: Candidate.Candidate<n,size>, +d: Index.At(n), +p: Index.At(size),
    cof: ContainsOf(n,size,U,s,bij,root_v,c)) ->
    Embedding.Embedding<
      Structural.ContainsFiber<n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>,
      Index.At(Count.contains_count(n,size,c,d,p)),
      Index.At(size),Index.At(Count.contains_count(n,size,c,d,p)),
      Structural.contains_fiber_key(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p),
      Fn.identity(Index.At(Count.contains_count(n,size,c,d,p)))>:
  +row: Finite.Vec(Bool,size) = Candidate.contains_row(n,size,c,d,p)
  +k: Nat = Count.contains_count(n,size,c,d,p)
  +rc: Iso.Code<Structural.ContainsFiber<n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>,Index.At(k)> =
    cf_to_idx_code(n,size,U,s,bij,root_v,c,d,p)
  Embedding.Embedding{
    rc,
    len => ws => cf_to_idx_batch(n,size,U,s,bij,root_v,c,d,p,len,ws,cof),
    w1 => w2 => j1 => j2 => same => r1 => r2 =>
      Structural.with_iso_rel(Unit,Unit,
        Structural.ContainsFiber<n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>,Index.At(k),
        Embedding.point(Structural.ContainsFiber<n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>),
        Embedding.point(Index.At(k)),rc,w1,j1,{j1 == j2 : Index.At(k)},r1,c1 => e1 =>
      Structural.with_iso_rel(Unit,Unit,
        Structural.ContainsFiber<n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>,Index.At(k),
        Embedding.point(Structural.ContainsFiber<n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>),
        Embedding.point(Index.At(k)),rc,w2,j2,{j1 == j2 : Index.At(k)},r2,c2 => e2 =>
        Count.enum_true_injective(size,row,j1,j2,
          Equal.trans(Index.At(size),Count.enum_true(size,row,j1),
            Structural.contains_fiber_obj(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p,w1),
            Count.enum_true(size,row,j2),
            Equal.sym(Index.At(size),
              Structural.contains_fiber_obj(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p,w1),
              Count.enum_true(size,row,j1),
              Structural.unwrap_iso_witness(cf_to_idx_pred(n,size,U,s,bij,root_v,c,d,p,w1,j1),c1)),
            Equal.trans(Index.At(size),
              Structural.contains_fiber_obj(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p,w1),
              Structural.contains_fiber_obj(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p,w2),
              Count.enum_true(size,row,j2),same,
              Structural.unwrap_iso_witness(cf_to_idx_pred(n,size,U,s,bij,root_v,c,d,p,w2,j2),c2)))))),
    w1 => w2 => j1 => j2 => same => r1 => r2 =>
      Structural.with_iso_rel(Unit,Unit,
        Structural.ContainsFiber<n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>,Index.At(k),
        Embedding.point(Structural.ContainsFiber<n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>),
        Embedding.point(Index.At(k)),rc,w1,j1,
        {Structural.contains_fiber_obj(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p,w1) ==
         Structural.contains_fiber_obj(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p,w2) : Index.At(size)},
        r1,c1 => e1 =>
      Structural.with_iso_rel(Unit,Unit,
        Structural.ContainsFiber<n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>,Index.At(k),
        Embedding.point(Structural.ContainsFiber<n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>),
        Embedding.point(Index.At(k)),rc,w2,j2,
        {Structural.contains_fiber_obj(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p,w1) ==
         Structural.contains_fiber_obj(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p,w2) : Index.At(size)},
        r2,c2 => e2 =>
        Equal.trans(Index.At(size),
          Structural.contains_fiber_obj(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p,w1),
          Count.enum_true(size,row,j1),
          Structural.contains_fiber_obj(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p,w2),
          Structural.unwrap_iso_witness(cf_to_idx_pred(n,size,U,s,bij,root_v,c,d,p,w1,j1),c1),
          Equal.trans(Index.At(size),Count.enum_true(size,row,j1),Count.enum_true(size,row,j2),
            Structural.contains_fiber_obj(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p,w2),
            Equal.cong(Index.At(k),Index.At(size),j => Count.enum_true(size,row,j),j1,j2,same),
            Equal.sym(Index.At(size),
              Structural.contains_fiber_obj(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p,w2),
              Count.enum_true(size,row,j2),
              Structural.unwrap_iso_witness(cf_to_idx_pred(n,size,U,s,bij,root_v,c,d,p,w2,j2),c2))))))
  }

def idx_to_cf_pred(+n: Nat, +size: Nat, -U: Data, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +c: Candidate.Candidate<n,size>, +d: Index.At(n), +p: Index.At(size),
    j: Index.At(Count.contains_count(n,size,c,d,p)),
    w: Structural.ContainsFiber<n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>) -> Data:
  {Count.enum_true(size,Candidate.contains_row(n,size,c,d,p),j) ==
   Structural.contains_fiber_obj(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p,w) : Index.At(size)}

def idx_to_cf_code(+n: Nat, +size: Nat, -U: Data, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +c: Candidate.Candidate<n,size>, +d: Index.At(n), +p: Index.At(size)) ->
    Iso.Code<Index.At(Count.contains_count(n,size,c,d,p)),
      Structural.ContainsFiber<n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>>:
  Iso.Code{idx_to_cf_pred(n,size,U,s,bij,root_v,c,d,p)}

def cf_queries_of_js(+n: Nat, +size: Nat, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), +p: Index.At(size), +len: Nat,
    +js: Finite.Vec(Index.At(Count.contains_count(n,size,c,d,p)),len)) ->
    Finite.Vec(ContainsQuery<n,size,c>,len):
  match len:
    case 0n: Unit{}
    case 1n+q:
      match js:
        case Finite.Cell{j,jt}:
          +row: Finite.Vec(Bool,size) = Candidate.contains_row(n,size,c,d,p)
          Finite.Cell{
            ContainsQuery{d,p,Count.enum_true(size,row,j),Count.enum_true_ok(size,row,j)},
            cf_queries_of_js(n,size,c,d,p,q,jt)}

def idx_to_cf_zip_step(+n: Nat, +size: Nat, -U: Data, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +c: Candidate.Candidate<n,size>, +d: Index.At(n), +p: Index.At(size), +q: Nat,
    +j: Index.At(Count.contains_count(n,size,c,d,p)),
    +jt: Finite.Vec(Index.At(Count.contains_count(n,size,c,d,p)),q),
    +mem: Structural.InContains(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),
      d,p,Count.enum_true(size,Candidate.contains_row(n,size,c,d,p),j)),
    rec: Batch.ForwardAt(Unit,Unit,
      Index.At(Count.contains_count(n,size,c,d,p)),
      Structural.ContainsFiber<n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>,
      Embedding.point(Index.At(Count.contains_count(n,size,c,d,p))),
      Embedding.point(Structural.ContainsFiber<n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>),
      idx_to_cf_code(n,size,U,s,bij,root_v,c,d,p),q,jt)) ->
    Batch.ForwardAt(Unit,Unit,
      Index.At(Count.contains_count(n,size,c,d,p)),
      Structural.ContainsFiber<n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>,
      Embedding.point(Index.At(Count.contains_count(n,size,c,d,p))),
      Embedding.point(Structural.ContainsFiber<n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>),
      idx_to_cf_code(n,size,U,s,bij,root_v,c,d,p),1n+q,Finite.Cell{j,jt}):
  match rec:
    case (ws,rels):
      +x: Index.At(size) = Count.enum_true(size,Candidate.contains_row(n,size,c,d,p),j)
      (Finite.Cell{Structural.ContainsFiber{x,mem},ws},
       Finite.Cell{Iso.Rel{Iso.Witness{{==}},Ends.Ends{{==},{==}}},rels})

def idx_to_cf_zip(+n: Nat, +size: Nat, -U: Data, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +c: Candidate.Candidate<n,size>, +d: Index.At(n), +p: Index.At(size), +len: Nat,
    +js: Finite.Vec(Index.At(Count.contains_count(n,size,c,d,p)),len),
    +wits: VecContainsWit(n,size,U,s,bij,root_v,c,len,cf_queries_of_js(n,size,c,d,p,len,js))) ->
    Batch.ForwardAt(Unit,Unit,
      Index.At(Count.contains_count(n,size,c,d,p)),
      Structural.ContainsFiber<n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>,
      Embedding.point(Index.At(Count.contains_count(n,size,c,d,p))),
      Embedding.point(Structural.ContainsFiber<n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>),
      idx_to_cf_code(n,size,U,s,bij,root_v,c,d,p),len,js):
  match len:
    case 0n: (Unit{},Unit{})
    case 1n+q:
      match js:
        case Finite.Cell{j,jt}:
          match wits:
            case Finite.Cell{mem,wt}:
              idx_to_cf_zip_step(n,size,U,s,bij,root_v,c,d,p,q,j,jt,mem,
                idx_to_cf_zip(n,size,U,s,bij,root_v,c,d,p,q,jt,wt))

def idx_to_cf_emb(+n: Nat, +size: Nat, -U: Data, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +c: Candidate.Candidate<n,size>, +d: Index.At(n), +p: Index.At(size),
    cto: BatchContainsTo(n,size,U,s,bij,root_v,c)) ->
    Embedding.Embedding<
      Index.At(Count.contains_count(n,size,c,d,p)),
      Structural.ContainsFiber<n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>,
      Index.At(Count.contains_count(n,size,c,d,p)),Index.At(size),
      Fn.identity(Index.At(Count.contains_count(n,size,c,d,p))),
      Structural.contains_fiber_key(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p)>:
  +row: Finite.Vec(Bool,size) = Candidate.contains_row(n,size,c,d,p)
  +k: Nat = Count.contains_count(n,size,c,d,p)
  +rc: Iso.Code<Index.At(k),Structural.ContainsFiber<n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>> =
    idx_to_cf_code(n,size,U,s,bij,root_v,c,d,p)
  Embedding.Embedding{
    rc,
    len => js => idx_to_cf_zip(n,size,U,s,bij,root_v,c,d,p,len,js,
      cto(len,cf_queries_of_js(n,size,c,d,p,len,js))),
    j1 => j2 => w1 => w2 => same => r1 => r2 =>
      Structural.with_iso_rel(Unit,Unit,
        Index.At(k),Structural.ContainsFiber<n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>,
        Embedding.point(Index.At(k)),
        Embedding.point(Structural.ContainsFiber<n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>),
        rc,j1,w1,
        {Structural.contains_fiber_obj(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p,w1) ==
         Structural.contains_fiber_obj(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p,w2) : Index.At(size)},
        r1,c1 => e1 =>
      Structural.with_iso_rel(Unit,Unit,
        Index.At(k),Structural.ContainsFiber<n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>,
        Embedding.point(Index.At(k)),
        Embedding.point(Structural.ContainsFiber<n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>),
        rc,j2,w2,
        {Structural.contains_fiber_obj(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p,w1) ==
         Structural.contains_fiber_obj(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p,w2) : Index.At(size)},
        r2,c2 => e2 =>
        Equal.trans(Index.At(size),
          Structural.contains_fiber_obj(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p,w1),
          Count.enum_true(size,row,j1),
          Structural.contains_fiber_obj(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p,w2),
          Equal.sym(Index.At(size),Count.enum_true(size,row,j1),
            Structural.contains_fiber_obj(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p,w1),
            Structural.unwrap_iso_witness(idx_to_cf_pred(n,size,U,s,bij,root_v,c,d,p,j1,w1),c1)),
          Equal.trans(Index.At(size),Count.enum_true(size,row,j1),Count.enum_true(size,row,j2),
            Structural.contains_fiber_obj(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p,w2),
            Equal.cong(Index.At(k),Index.At(size),j => Count.enum_true(size,row,j),j1,j2,same),
            Structural.unwrap_iso_witness(idx_to_cf_pred(n,size,U,s,bij,root_v,c,d,p,j2,w2),c2))))),
    j1 => j2 => w1 => w2 => same => r1 => r2 =>
      Structural.with_iso_rel(Unit,Unit,
        Index.At(k),Structural.ContainsFiber<n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>,
        Embedding.point(Index.At(k)),
        Embedding.point(Structural.ContainsFiber<n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>),
        rc,j1,w1,{j1 == j2 : Index.At(k)},r1,c1 => e1 =>
      Structural.with_iso_rel(Unit,Unit,
        Index.At(k),Structural.ContainsFiber<n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>,
        Embedding.point(Index.At(k)),
        Embedding.point(Structural.ContainsFiber<n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>),
        rc,j2,w2,{j1 == j2 : Index.At(k)},r2,c2 => e2 =>
        Count.enum_true_injective(size,row,j1,j2,
          Equal.trans(Index.At(size),Count.enum_true(size,row,j1),
            Structural.contains_fiber_obj(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p,w1),
            Count.enum_true(size,row,j2),
            Structural.unwrap_iso_witness(idx_to_cf_pred(n,size,U,s,bij,root_v,c,d,p,j1,w1),c1),
            Equal.trans(Index.At(size),
              Structural.contains_fiber_obj(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p,w1),
              Structural.contains_fiber_obj(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p,w2),
              Count.enum_true(size,row,j2),same,
              Equal.sym(Index.At(size),Count.enum_true(size,row,j2),
                Structural.contains_fiber_obj(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p,w2),
                Structural.unwrap_iso_witness(idx_to_cf_pred(n,size,U,s,bij,root_v,c,d,p,j2,w2),c2)))))))
  }

# --- ChildFiber <-> Index.At(child_count) ---
def chf_to_idx_pred(+n: Nat, +size: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +c: Candidate.Candidate<n,size>, +d: Index.At(n), +p: Index.At(size),
    w: Structural.ChildFiber<n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>,
    j: Index.At(Count.child_count(n,size,m,c,d,p))) -> Data:
  {Structural.child_fiber_obj(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p,w) ==
   Count.enum_true(size,Count.child_flags(n,size,m,c,d,p),j) : Index.At(size)}

def chf_to_idx_code(+n: Nat, +size: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +c: Candidate.Candidate<n,size>, +d: Index.At(n), +p: Index.At(size)) ->
    Iso.Code<Structural.ChildFiber<n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>,
      Index.At(Count.child_count(n,size,m,c,d,p))>:
  Iso.Code{chf_to_idx_pred(n,size,U,m,s,bij,root_v,c,d,p)}

def chf_to_idx_cons(+n: Nat, +size: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +c: Candidate.Candidate<n,size>, +d: Index.At(n), +p: Index.At(size), +q: Nat,
    +e: Index.At(n), +x: Index.At(size),
    +is_c: {Core.row_parent(n,m,e) == Some{d} : Maybe<&2,Index.At(n)>},
    +mem: Structural.InContains(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),e,p,x),
    +wt: Finite.Vec(Structural.ChildFiber<n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>,q),
    +j: Index.At(Count.child_count(n,size,m,c,d,p)),
    heq: {x == Count.enum_true(size,Count.child_flags(n,size,m,c,d,p),j) : Index.At(size)},
    rec: Batch.ForwardAt(Unit,Unit,
      Structural.ChildFiber<n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>,
      Index.At(Count.child_count(n,size,m,c,d,p)),
      Embedding.point(Structural.ChildFiber<n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>),
      Embedding.point(Index.At(Count.child_count(n,size,m,c,d,p))),
      chf_to_idx_code(n,size,U,m,s,bij,root_v,c,d,p),q,wt)) ->
    Batch.ForwardAt(Unit,Unit,
      Structural.ChildFiber<n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>,
      Index.At(Count.child_count(n,size,m,c,d,p)),
      Embedding.point(Structural.ChildFiber<n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>),
      Embedding.point(Index.At(Count.child_count(n,size,m,c,d,p))),
      chf_to_idx_code(n,size,U,m,s,bij,root_v,c,d,p),1n+q,Finite.Cell{Structural.ChildFiber{e,x,is_c,mem},wt}):
  match rec:
    case (js,rels):
      (Finite.Cell{j,js},
       Finite.Cell{Iso.Rel{Iso.Witness{heq},Ends.Ends{{==},{==}}},rels})

def chf_to_idx_decide(+n: Nat, +size: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +c: Candidate.Candidate<n,size>, +d: Index.At(n), +p: Index.At(size), +q: Nat,
    +e: Index.At(n), +x: Index.At(size),
    +is_c: {Core.row_parent(n,m,e) == Some{d} : Maybe<&2,Index.At(n)>},
    +mem: Structural.InContains(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),e,p,x),
    +wt: Finite.Vec(Structural.ChildFiber<n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>,q),
    +b: Bool, hb: {Candidate.contains_bit(n,size,c,e,p,x) == b : Bool},
    cof: ContainsOf(n,size,U,s,bij,root_v,c),
    rec: ContainsOf(n,size,U,s,bij,root_v,c) ->
      Batch.ForwardAt(Unit,Unit,
        Structural.ChildFiber<n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>,
        Index.At(Count.child_count(n,size,m,c,d,p)),
        Embedding.point(Structural.ChildFiber<n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>),
        Embedding.point(Index.At(Count.child_count(n,size,m,c,d,p))),
        chf_to_idx_code(n,size,U,m,s,bij,root_v,c,d,p),q,wt)) ->
    Batch.ForwardAt(Unit,Unit,
      Structural.ChildFiber<n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>,
      Index.At(Count.child_count(n,size,m,c,d,p)),
      Embedding.point(Structural.ChildFiber<n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>),
      Embedding.point(Index.At(Count.child_count(n,size,m,c,d,p))),
      chf_to_idx_code(n,size,U,m,s,bij,root_v,c,d,p),1n+q,Finite.Cell{Structural.ChildFiber{e,x,is_c,mem},wt}):
  match b:
    case True{}:
      +fl: Finite.Vec(Bool,size) = Count.child_flags(n,size,m,c,d,p)
      +hfl: {Finite.get(Bool,size,fl,x) == True{} : Bool} =
        Count.child_fiber_to_flag(n,size,m,c,d,p,e,x,is_c,Candidate.in_contains_of(n,size,c,e,p,x,hb))
      +j: Index.At(Count.child_count(n,size,m,c,d,p)) = Count.pos_of_true(size,fl,x,hfl)
      chf_to_idx_cons(n,size,U,m,s,bij,root_v,c,d,p,q,e,x,is_c,mem,wt,j,
        Equal.sym(Index.At(size),Count.enum_true(size,fl,j),x,Count.enum_pos_roundtrip(size,fl,x,hfl)),
        rec(cof))
    case False{}:
      Index.absurd(
        Batch.ForwardAt(Unit,Unit,
          Structural.ChildFiber<n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>,
          Index.At(Count.child_count(n,size,m,c,d,p)),
          Embedding.point(Structural.ChildFiber<n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>),
          Embedding.point(Index.At(Count.child_count(n,size,m,c,d,p))),
          chf_to_idx_code(n,size,U,m,s,bij,root_v,c,d,p),1n+q,Finite.Cell{Structural.ChildFiber{e,x,is_c,mem},wt}),
        Correctness.false_absurd(Candidate.contains_bit(n,size,c,e,p,x),hb,cof(e,p,x,mem)))

def chf_to_idx_batch(+n: Nat, +size: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +c: Candidate.Candidate<n,size>, +d: Index.At(n), +p: Index.At(size),
    +len: Nat,
    +ws: Finite.Vec(Structural.ChildFiber<n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>,len),
    cof: ContainsOf(n,size,U,s,bij,root_v,c)) ->
    Batch.ForwardAt(Unit,Unit,
      Structural.ChildFiber<n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>,
      Index.At(Count.child_count(n,size,m,c,d,p)),
      Embedding.point(Structural.ChildFiber<n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>),
      Embedding.point(Index.At(Count.child_count(n,size,m,c,d,p))),
      chf_to_idx_code(n,size,U,m,s,bij,root_v,c,d,p),len,ws):
  match len:
    case 0n: (Unit{},Unit{})
    case 1n+q:
      match ws:
        case Finite.Cell{w,wt}:
          Structural.with_child_fiber(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p,
            z => ContainsOf(n,size,U,s,bij,root_v,c) ->
              Batch.ForwardAt(Unit,Unit,
                Structural.ChildFiber<n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>,
                Index.At(Count.child_count(n,size,m,c,d,p)),
                Embedding.point(Structural.ChildFiber<n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>),
                Embedding.point(Index.At(Count.child_count(n,size,m,c,d,p))),
                chf_to_idx_code(n,size,U,m,s,bij,root_v,c,d,p),1n+q,Finite.Cell{z,wt}),
            w,
            e => x => is_c => mem => cof2 =>
              chf_to_idx_decide(n,size,U,m,s,bij,root_v,c,d,p,q,e,x,is_c,mem,wt,
                Candidate.contains_bit(n,size,c,e,p,x),{==},cof2,
                cof3 => chf_to_idx_batch(n,size,U,m,s,bij,root_v,c,d,p,q,wt,cof3)))(cof)

def chf_to_idx_emb(+n: Nat, +size: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +c: Candidate.Candidate<n,size>, +d: Index.At(n), +p: Index.At(size),
    cof: ContainsOf(n,size,U,s,bij,root_v,c)) ->
    Embedding.Embedding<
      Structural.ChildFiber<n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>,
      Index.At(Count.child_count(n,size,m,c,d,p)),
      Index.At(size),Index.At(Count.child_count(n,size,m,c,d,p)),
      Structural.child_fiber_key(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p),
      Fn.identity(Index.At(Count.child_count(n,size,m,c,d,p)))>:
  +fl: Finite.Vec(Bool,size) = Count.child_flags(n,size,m,c,d,p)
  +k: Nat = Count.child_count(n,size,m,c,d,p)
  +rc: Iso.Code<Structural.ChildFiber<n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>,Index.At(k)> =
    chf_to_idx_code(n,size,U,m,s,bij,root_v,c,d,p)
  Embedding.Embedding{
    rc,
    len => ws => chf_to_idx_batch(n,size,U,m,s,bij,root_v,c,d,p,len,ws,cof),
    w1 => w2 => j1 => j2 => same => r1 => r2 =>
      Structural.with_iso_rel(Unit,Unit,
        Structural.ChildFiber<n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>,Index.At(k),
        Embedding.point(Structural.ChildFiber<n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>),
        Embedding.point(Index.At(k)),rc,w1,j1,{j1 == j2 : Index.At(k)},r1,c1 => e1 =>
      Structural.with_iso_rel(Unit,Unit,
        Structural.ChildFiber<n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>,Index.At(k),
        Embedding.point(Structural.ChildFiber<n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>),
        Embedding.point(Index.At(k)),rc,w2,j2,{j1 == j2 : Index.At(k)},r2,c2 => e2 =>
        Count.enum_true_injective(size,fl,j1,j2,
          Equal.trans(Index.At(size),Count.enum_true(size,fl,j1),
            Structural.child_fiber_obj(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p,w1),
            Count.enum_true(size,fl,j2),
            Equal.sym(Index.At(size),
              Structural.child_fiber_obj(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p,w1),
              Count.enum_true(size,fl,j1),
              Structural.unwrap_iso_witness(chf_to_idx_pred(n,size,U,m,s,bij,root_v,c,d,p,w1,j1),c1)),
            Equal.trans(Index.At(size),
              Structural.child_fiber_obj(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p,w1),
              Structural.child_fiber_obj(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p,w2),
              Count.enum_true(size,fl,j2),same,
              Structural.unwrap_iso_witness(chf_to_idx_pred(n,size,U,m,s,bij,root_v,c,d,p,w2,j2),c2)))))),
    w1 => w2 => j1 => j2 => same => r1 => r2 =>
      Structural.with_iso_rel(Unit,Unit,
        Structural.ChildFiber<n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>,Index.At(k),
        Embedding.point(Structural.ChildFiber<n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>),
        Embedding.point(Index.At(k)),rc,w1,j1,
        {Structural.child_fiber_obj(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p,w1) ==
         Structural.child_fiber_obj(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p,w2) : Index.At(size)},
        r1,c1 => e1 =>
      Structural.with_iso_rel(Unit,Unit,
        Structural.ChildFiber<n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>,Index.At(k),
        Embedding.point(Structural.ChildFiber<n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>),
        Embedding.point(Index.At(k)),rc,w2,j2,
        {Structural.child_fiber_obj(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p,w1) ==
         Structural.child_fiber_obj(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p,w2) : Index.At(size)},
        r2,c2 => e2 =>
        Equal.trans(Index.At(size),
          Structural.child_fiber_obj(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p,w1),
          Count.enum_true(size,fl,j1),
          Structural.child_fiber_obj(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p,w2),
          Structural.unwrap_iso_witness(chf_to_idx_pred(n,size,U,m,s,bij,root_v,c,d,p,w1,j1),c1),
          Equal.trans(Index.At(size),Count.enum_true(size,fl,j1),Count.enum_true(size,fl,j2),
            Structural.child_fiber_obj(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p,w2),
            Equal.cong(Index.At(k),Index.At(size),j => Count.enum_true(size,fl,j),j1,j2,same),
            Equal.sym(Index.At(size),
              Structural.child_fiber_obj(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p,w2),
              Count.enum_true(size,fl,j2),
              Structural.unwrap_iso_witness(chf_to_idx_pred(n,size,U,m,s,bij,root_v,c,d,p,w2,j2),c2))))))
  }

def idx_to_chf_pred(+n: Nat, +size: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +c: Candidate.Candidate<n,size>, +d: Index.At(n), +p: Index.At(size),
    j: Index.At(Count.child_count(n,size,m,c,d,p)),
    w: Structural.ChildFiber<n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>) -> Data:
  {Count.enum_true(size,Count.child_flags(n,size,m,c,d,p),j) ==
   Structural.child_fiber_obj(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p,w) : Index.At(size)}

def idx_to_chf_code(+n: Nat, +size: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +c: Candidate.Candidate<n,size>, +d: Index.At(n), +p: Index.At(size)) ->
    Iso.Code<Index.At(Count.child_count(n,size,m,c,d,p)),
      Structural.ChildFiber<n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>>:
  Iso.Code{idx_to_chf_pred(n,size,U,m,s,bij,root_v,c,d,p)}

type ChildSpec<-n: Nat, -size: Nat, -m: Core.Core<n>, -c: Candidate.Candidate<n,size>,
    -d: Index.At(n), -p: Index.At(size)> is Data:
  ChildSpec{
    +child_decl: Index.At(n),
    +obj: Index.At(size),
    +is_child: {Core.row_parent(n,m,child_decl) == Some{d} : Maybe<&2,Index.At(n)>},
    +ok: {Candidate.contains_bit(n,size,c,child_decl,p,obj) == True{} : Bool}
  }

def child_spec_of_wit(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), +p: Index.At(size), +x: Index.At(size),
    wit: Core.VecGood<n,Count.child_decls_flags(n,n,size,m,c,d,p,x,Core.indices_vec(n))>) ->
    ChildSpec<n,size,m,c,d,p>:
  match wit:
    case Core.VecGood{i,hi}:
      +i: Index.At(n) = i
      +es: Finite.Vec(Index.At(n),n) = Core.indices_vec(n)
      +e: Index.At(n) = Finite.get(Index.At(n),n,es,i)
      +hbit: {Count.is_child_at(n,size,m,c,d,p,x,e) == True{} : Bool} =
        Equal.trans(Bool,Count.is_child_at(n,size,m,c,d,p,x,e),
          Finite.get(Bool,n,Count.child_decls_flags(n,n,size,m,c,d,p,x,es),i),True{},
          Equal.sym(Bool,Finite.get(Bool,n,Count.child_decls_flags(n,n,size,m,c,d,p,x,es),i),
            Count.is_child_at(n,size,m,c,d,p,x,e),
            Count.get_child_decls_flags(n,n,size,m,c,d,p,x,es,i)),hi)
      ChildSpec{
        e,x,
        Core.opt_idx_eq_sound(n,Core.row_parent(n,m,e),Some{d},
          Lookup.and_left(Core.opt_idx_eq(n,Core.row_parent(n,m,e),Some{d}),
            Candidate.contains_bit(n,size,c,e,p,x),hbit)),
        Lookup.and_right(Core.opt_idx_eq(n,Core.row_parent(n,m,e),Some{d}),
          Candidate.contains_bit(n,size,c,e,p,x),hbit)
      }

def child_spec_obj(-n: Nat, -size: Nat, -m: Core.Core<n>, -c: Candidate.Candidate<n,size>,
    -d: Index.At(n), -p: Index.At(size), sp: ChildSpec<n,size,m,c,d,p>) -> Index.At(size):
  match sp:
    case ChildSpec{e,x,is_c,ok}: x

def child_spec_of_wit_obj(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), +p: Index.At(size), +x: Index.At(size),
    wit: Core.VecGood<n,Count.child_decls_flags(n,n,size,m,c,d,p,x,Core.indices_vec(n))>) ->
    {child_spec_obj(n,size,m,c,d,p,child_spec_of_wit(n,size,m,c,d,p,x,wit)) == x : Index.At(size)}:
  match wit:
    case Core.VecGood{i,hi}: {==}

def child_spec_at_j(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), +p: Index.At(size), +j: Index.At(Count.child_count(n,size,m,c,d,p))) ->
    ChildSpec<n,size,m,c,d,p>:
  +fl: Finite.Vec(Bool,size) = Count.child_flags(n,size,m,c,d,p)
  +x: Index.At(size) = Count.enum_true(size,fl,j)
  +hobj: {Count.is_child_obj(n,size,m,c,d,p,x) == True{} : Bool} =
    Equal.trans(Bool,Count.is_child_obj(n,size,m,c,d,p,x),
      Finite.get(Bool,size,fl,x),True{},
      Equal.sym(Bool,Finite.get(Bool,size,fl,x),Count.is_child_obj(n,size,m,c,d,p,x),
        Count.get_child_flags(n,size,m,c,d,p,x)),
      Count.enum_true_ok(size,fl,j))
  child_spec_of_wit(n,size,m,c,d,p,x,
    Core.vec_any_witness(n,Count.child_decls_flags(n,n,size,m,c,d,p,x,Core.indices_vec(n)),hobj))

def child_spec_at_j_obj(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), +p: Index.At(size), +j: Index.At(Count.child_count(n,size,m,c,d,p))) ->
    {child_spec_obj(n,size,m,c,d,p,child_spec_at_j(n,size,m,c,d,p,j)) ==
     Count.enum_true(size,Count.child_flags(n,size,m,c,d,p),j) : Index.At(size)}:
  +fl: Finite.Vec(Bool,size) = Count.child_flags(n,size,m,c,d,p)
  +x: Index.At(size) = Count.enum_true(size,fl,j)
  +hobj: {Count.is_child_obj(n,size,m,c,d,p,x) == True{} : Bool} =
    Equal.trans(Bool,Count.is_child_obj(n,size,m,c,d,p,x),
      Finite.get(Bool,size,fl,x),True{},
      Equal.sym(Bool,Finite.get(Bool,size,fl,x),Count.is_child_obj(n,size,m,c,d,p,x),
        Count.get_child_flags(n,size,m,c,d,p,x)),
      Count.enum_true_ok(size,fl,j))
  child_spec_of_wit_obj(n,size,m,c,d,p,x,
    Core.vec_any_witness(n,Count.child_decls_flags(n,n,size,m,c,d,p,x,Core.indices_vec(n)),hobj))

def child_spec_query(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), +p: Index.At(size), sp: ChildSpec<n,size,m,c,d,p>) -> ContainsQuery<n,size,c>:
  match sp:
    case ChildSpec{e,x,is_c,ok}: ContainsQuery{e,p,x,ok}

def chf_queries_of_js(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), +p: Index.At(size), +len: Nat,
    +js: Finite.Vec(Index.At(Count.child_count(n,size,m,c,d,p)),len)) ->
    Finite.Vec(ContainsQuery<n,size,c>,len):
  match len:
    case 0n: Unit{}
    case 1n+q:
      match js:
        case Finite.Cell{j,jt}:
          Finite.Cell{
            child_spec_query(n,size,m,c,d,p,child_spec_at_j(n,size,m,c,d,p,j)),
            chf_queries_of_js(n,size,m,c,d,p,q,jt)}

def idx_to_chf_zip_cons(+n: Nat, +size: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +c: Candidate.Candidate<n,size>, +d: Index.At(n), +p: Index.At(size), +q: Nat,
    +j: Index.At(Count.child_count(n,size,m,c,d,p)),
    +jt: Finite.Vec(Index.At(Count.child_count(n,size,m,c,d,p)),q),
    +e: Index.At(n), +x: Index.At(size),
    +is_c: {Core.row_parent(n,m,e) == Some{d} : Maybe<&2,Index.At(n)>},
    +mem: Structural.InContains(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),e,p,x),
    +hobj: {x == Count.enum_true(size,Count.child_flags(n,size,m,c,d,p),j) : Index.At(size)},
    rec_res: Batch.ForwardAt(Unit,Unit,
      Index.At(Count.child_count(n,size,m,c,d,p)),
      Structural.ChildFiber<n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>,
      Embedding.point(Index.At(Count.child_count(n,size,m,c,d,p))),
      Embedding.point(Structural.ChildFiber<n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>),
      idx_to_chf_code(n,size,U,m,s,bij,root_v,c,d,p),q,jt)) ->
    Batch.ForwardAt(Unit,Unit,
      Index.At(Count.child_count(n,size,m,c,d,p)),
      Structural.ChildFiber<n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>,
      Embedding.point(Index.At(Count.child_count(n,size,m,c,d,p))),
      Embedding.point(Structural.ChildFiber<n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>),
      idx_to_chf_code(n,size,U,m,s,bij,root_v,c,d,p),1n+q,Finite.Cell{j,jt}):
  match rec_res:
    case (ws,rels):
      (Finite.Cell{Structural.ChildFiber{e,x,is_c,mem},ws},
       Finite.Cell{
         Iso.Rel{
           Iso.Witness{Equal.sym(Index.At(size),x,
             Count.enum_true(size,Count.child_flags(n,size,m,c,d,p),j),hobj)},
           Ends.Ends{{==},{==}}},
         rels})

def idx_to_chf_zip_spec(+n: Nat, +size: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +c: Candidate.Candidate<n,size>, +d: Index.At(n), +p: Index.At(size), +q: Nat,
    +j: Index.At(Count.child_count(n,size,m,c,d,p)),
    +jt: Finite.Vec(Index.At(Count.child_count(n,size,m,c,d,p)),q),
    +sp: ChildSpec<n,size,m,c,d,p>,
    +hobj: {child_spec_obj(n,size,m,c,d,p,sp) ==
      Count.enum_true(size,Count.child_flags(n,size,m,c,d,p),j) : Index.At(size)},
    +wits: VecContainsWit(n,size,U,s,bij,root_v,c,1n+q,
      Finite.Cell{child_spec_query(n,size,m,c,d,p,sp),chf_queries_of_js(n,size,m,c,d,p,q,jt)}),
    rec: VecContainsWit(n,size,U,s,bij,root_v,c,q,chf_queries_of_js(n,size,m,c,d,p,q,jt)) ->
      Batch.ForwardAt(Unit,Unit,
        Index.At(Count.child_count(n,size,m,c,d,p)),
        Structural.ChildFiber<n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>,
        Embedding.point(Index.At(Count.child_count(n,size,m,c,d,p))),
        Embedding.point(Structural.ChildFiber<n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>),
        idx_to_chf_code(n,size,U,m,s,bij,root_v,c,d,p),q,jt)) ->
    Batch.ForwardAt(Unit,Unit,
      Index.At(Count.child_count(n,size,m,c,d,p)),
      Structural.ChildFiber<n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>,
      Embedding.point(Index.At(Count.child_count(n,size,m,c,d,p))),
      Embedding.point(Structural.ChildFiber<n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>),
      idx_to_chf_code(n,size,U,m,s,bij,root_v,c,d,p),1n+q,Finite.Cell{j,jt}):
  match sp:
    case ChildSpec{e,x,is_c,ok}:
      match wits:
        case Finite.Cell{mem,wt}:
          idx_to_chf_zip_cons(n,size,U,m,s,bij,root_v,c,d,p,q,j,jt,e,x,is_c,mem,hobj,rec(wt))

def idx_to_chf_zip(+n: Nat, +size: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +c: Candidate.Candidate<n,size>, +d: Index.At(n), +p: Index.At(size), +len: Nat,
    +js: Finite.Vec(Index.At(Count.child_count(n,size,m,c,d,p)),len),
    +wits: VecContainsWit(n,size,U,s,bij,root_v,c,len,chf_queries_of_js(n,size,m,c,d,p,len,js))) ->
    Batch.ForwardAt(Unit,Unit,
      Index.At(Count.child_count(n,size,m,c,d,p)),
      Structural.ChildFiber<n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>,
      Embedding.point(Index.At(Count.child_count(n,size,m,c,d,p))),
      Embedding.point(Structural.ChildFiber<n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>),
      idx_to_chf_code(n,size,U,m,s,bij,root_v,c,d,p),len,js):
  match len:
    case 0n: (Unit{},Unit{})
    case 1n+q:
      match js:
        case Finite.Cell{j,jt}:
          idx_to_chf_zip_spec(n,size,U,m,s,bij,root_v,c,d,p,q,j,jt,
            child_spec_at_j(n,size,m,c,d,p,j),
            child_spec_at_j_obj(n,size,m,c,d,p,j),
            wits,
            wt => idx_to_chf_zip(n,size,U,m,s,bij,root_v,c,d,p,q,jt,wt))

def idx_to_chf_emb(+n: Nat, +size: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +c: Candidate.Candidate<n,size>, +d: Index.At(n), +p: Index.At(size),
    cto: BatchContainsTo(n,size,U,s,bij,root_v,c)) ->
    Embedding.Embedding<
      Index.At(Count.child_count(n,size,m,c,d,p)),
      Structural.ChildFiber<n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>,
      Index.At(Count.child_count(n,size,m,c,d,p)),Index.At(size),
      Fn.identity(Index.At(Count.child_count(n,size,m,c,d,p))),
      Structural.child_fiber_key(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p)>:
  +fl: Finite.Vec(Bool,size) = Count.child_flags(n,size,m,c,d,p)
  +k: Nat = Count.child_count(n,size,m,c,d,p)
  +rc: Iso.Code<Index.At(k),Structural.ChildFiber<n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>> =
    idx_to_chf_code(n,size,U,m,s,bij,root_v,c,d,p)
  Embedding.Embedding{
    rc,
    len => js => idx_to_chf_zip(n,size,U,m,s,bij,root_v,c,d,p,len,js,
      cto(len,chf_queries_of_js(n,size,m,c,d,p,len,js))),
    j1 => j2 => w1 => w2 => same => r1 => r2 =>
      Structural.with_iso_rel(Unit,Unit,
        Index.At(k),Structural.ChildFiber<n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>,
        Embedding.point(Index.At(k)),
        Embedding.point(Structural.ChildFiber<n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>),
        rc,j1,w1,
        {Structural.child_fiber_obj(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p,w1) ==
         Structural.child_fiber_obj(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p,w2) : Index.At(size)},
        r1,c1 => e1 =>
      Structural.with_iso_rel(Unit,Unit,
        Index.At(k),Structural.ChildFiber<n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>,
        Embedding.point(Index.At(k)),
        Embedding.point(Structural.ChildFiber<n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>),
        rc,j2,w2,
        {Structural.child_fiber_obj(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p,w1) ==
         Structural.child_fiber_obj(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p,w2) : Index.At(size)},
        r2,c2 => e2 =>
        Equal.trans(Index.At(size),
          Structural.child_fiber_obj(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p,w1),
          Count.enum_true(size,fl,j1),
          Structural.child_fiber_obj(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p,w2),
          Equal.sym(Index.At(size),Count.enum_true(size,fl,j1),
            Structural.child_fiber_obj(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p,w1),
            Structural.unwrap_iso_witness(idx_to_chf_pred(n,size,U,m,s,bij,root_v,c,d,p,j1,w1),c1)),
          Equal.trans(Index.At(size),Count.enum_true(size,fl,j1),Count.enum_true(size,fl,j2),
            Structural.child_fiber_obj(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p,w2),
            Equal.cong(Index.At(k),Index.At(size),j => Count.enum_true(size,fl,j),j1,j2,same),
            Structural.unwrap_iso_witness(idx_to_chf_pred(n,size,U,m,s,bij,root_v,c,d,p,j2,w2),c2))))),
    j1 => j2 => w1 => w2 => same => r1 => r2 =>
      Structural.with_iso_rel(Unit,Unit,
        Index.At(k),Structural.ChildFiber<n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>,
        Embedding.point(Index.At(k)),
        Embedding.point(Structural.ChildFiber<n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>),
        rc,j1,w1,{j1 == j2 : Index.At(k)},r1,c1 => e1 =>
      Structural.with_iso_rel(Unit,Unit,
        Index.At(k),Structural.ChildFiber<n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>,
        Embedding.point(Index.At(k)),
        Embedding.point(Structural.ChildFiber<n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>),
        rc,j2,w2,{j1 == j2 : Index.At(k)},r2,c2 => e2 =>
        Count.enum_true_injective(size,fl,j1,j2,
          Equal.trans(Index.At(size),Count.enum_true(size,fl,j1),
            Structural.child_fiber_obj(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p,w1),
            Count.enum_true(size,fl,j2),
            Structural.unwrap_iso_witness(idx_to_chf_pred(n,size,U,m,s,bij,root_v,c,d,p,j1,w1),c1),
            Equal.trans(Index.At(size),
              Structural.child_fiber_obj(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p,w1),
              Structural.child_fiber_obj(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p,w2),
              Count.enum_true(size,fl,j2),same,
              Equal.sym(Index.At(size),Count.enum_true(size,fl,j2),
                Structural.child_fiber_obj(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p,w2),
                Structural.unwrap_iso_witness(idx_to_chf_pred(n,size,U,m,s,bij,root_v,c,d,p,j2,w2),c2)))))))
  }

# ============================================================================
# Section 3: representable_of (Renamed Satisfaction -> Checker == True -> Realize)
# ============================================================================

def ren_bool_certify_true(+b: Bool, +val: Bool, hval: {b == val : Bool},
    refute: {b == False{} : Bool} -> Empty) -> {b == True{} : Bool}:
  match val:
    case True{}: hval
    case False{}: Index.absurd({b == True{} : Bool},refute(hval))

def ren_opt_head_bit_of(+n: Nat, +size: Nat, -U: Data, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +c: Candidate.Candidate<n,size>, +o: Maybe<&2,Index.At(n)>, +k: Index.At(n), +x: Index.At(size),
    ho: {o == Some{k} : Maybe<&2,Index.At(n)>},
    mem: Structural.InHead(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),k,x),
    hof: HeadOf(n,size,U,s,bij,root_v,c)) -> {Checker.opt_head_bit(n,size,c,o,x) == True{} : Bool}:
  Equal.trans(Bool,Checker.opt_head_bit(n,size,c,o,x),Candidate.head_bit(n,size,c,k,x),True{},
    Equal.cong(Maybe<&2,Index.At(n)>,Bool,z => Checker.opt_head_bit(n,size,c,z,x),o,Some{k},ho),
    hof(k,x,mem))

def ren_typed_and_true(+n: Nat, +size: Nat, -U: Data, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +c: Candidate.Candidate<n,size>, +d: Index.At(n), +x: Index.At(size),
    +o: Maybe<&2,Index.At(n)>, +k: Index.At(n), +y: Index.At(size),
    ho: {o == Some{k} : Maybe<&2,Index.At(n)>},
    hdx: Structural.InHead(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,x),
    hky: Structural.InHead(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),k,y),
    +b1: Bool, hb1: {Candidate.head_bit(n,size,c,d,x) == b1 : Bool},
    hof: HeadOf(n,size,U,s,bij,root_v,c)) ->
    {Bool.and(Candidate.head_bit(n,size,c,d,x),Checker.opt_head_bit(n,size,c,o,y)) == True{} : Bool}:
  match b1:
    case False{}:
      Index.absurd(
        {Bool.and(Candidate.head_bit(n,size,c,d,x),Checker.opt_head_bit(n,size,c,o,y)) == True{} : Bool},
        Correctness.false_absurd(Candidate.head_bit(n,size,c,d,x),hb1,hof(d,x,hdx)))
    case True{}:
      Lookup.and_join(Candidate.head_bit(n,size,c,d,x),Checker.opt_head_bit(n,size,c,o,y),
        hb1,ren_opt_head_bit_of(n,size,U,s,bij,root_v,c,o,k,y,ho,hky,hof))

def ren_ctyped_res(+n: Nat, +size: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +c: Candidate.Candidate<n,size>, +d: Index.At(n), +p: Index.At(size), +x: Index.At(size),
    hof: HeadOf(n,size,U,s,bij,root_v,c),
    res: Structural.InHead(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,x) &
      (&k: Index.At(n) ->
        ({Core.row_parent(n,m,d) == Some{k} : Maybe<&2,Index.At(n)>} &
         Structural.InHead(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),k,p)))) ->
    {Bool.and(Candidate.head_bit(n,size,c,d,x),
       Checker.opt_head_bit(n,size,c,Core.row_parent(n,m,d),p)) == True{} : Bool}:
  match res:
    case (hdx,(+k,(hpar,hkp))):
      ren_typed_and_true(n,size,U,s,bij,root_v,c,d,x,Core.row_parent(n,m,d),k,p,hpar,hdx,hkp,
        Candidate.head_bit(n,size,c,d,x),{==},hof)

def ren_dtyped_res(+n: Nat, +size: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +c: Candidate.Candidate<n,size>, +d: Index.At(n), +x: Index.At(size), +t: Index.At(size),
    hof: HeadOf(n,size,U,s,bij,root_v,c),
    res: Structural.InHead(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,x) &
      (&k: Index.At(n) ->
        ({Core.row_target(n,m,d) == Some{k} : Maybe<&2,Index.At(n)>} &
         Structural.InHead(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),k,t)))) ->
    {Bool.and(Candidate.head_bit(n,size,c,d,x),
       Checker.opt_head_bit(n,size,c,Core.row_target(n,m,d),t)) == True{} : Bool}:
  match res:
    case (hdx,(+k,(htgt,hkt))):
      ren_typed_and_true(n,size,U,s,bij,root_v,c,d,x,Core.row_target(n,m,d),k,t,htgt,hdx,hkt,
        Candidate.head_bit(n,size,c,d,x),{==},hof)

def ren_typed_check(+n: Nat, +size: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +tables: DecidableTables<n,size>,
    dec: DecidableConfig<n,size,U,s,bij,root_v,tables>,
    typed: Structural.Typed(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v)),
    +bc: Bool, hbc: {Checker.all_q3_decl(n,size,m,encode(n,size,root_v,tables),Checker.Q3ContainsTyped{}) == bc : Bool}) ->
    {Checker.check_typed(n,size,m,encode(n,size,root_v,tables)) == True{} : Bool}:
  match dec:
    case DecidableConfig{hto,hof,cto,cof,dto,dof}:
      match typed:
        case (ct,dt):
          match bc:
            case False{}:
              +c: Candidate.Candidate<n,size> = encode(n,size,root_v,tables)
              Index.absurd({Checker.check_typed(n,size,m,c) == True{} : Bool},
                Correctness.false_absurd(Checker.all_q3_decl(n,size,m,c,Checker.Q3ContainsTyped{}),hbc,
                  Correctness.all_q3_decl_certify(n,size,m,c,Checker.Q3ContainsTyped{},d =>
                    Correctness.all_q1_obj_certify(n,size,m,c,Checker.Q1ContainsTypedP{d},p =>
                      Correctness.all_q0_obj_certify(n,size,m,c,Checker.Q0ContainsTypedX{d,p},x =>
                        Correctness.imp_complete(Candidate.contains_bit(n,size,c,d,p,x),
                          Bool.and(Candidate.head_bit(n,size,c,d,x),
                            Checker.opt_head_bit(n,size,c,Core.row_parent(n,m,d),p)),
                          hc => ren_ctyped_res(n,size,U,m,s,bij,root_v,c,d,p,x,hof,
                            ct(d,p,x,batch_contains_one(n,size,U,s,bij,root_v,c,cto,d,p,x,hc)))))))))
            case True{}:
              +c: Candidate.Candidate<n,size> = encode(n,size,root_v,tables)
              Lookup.and_join(
                Checker.all_q3_decl(n,size,m,c,Checker.Q3ContainsTyped{}),
                Checker.all_q3_decl(n,size,m,c,Checker.Q3DerefTyped{}),
                hbc,
                Correctness.all_q3_decl_certify(n,size,m,c,Checker.Q3DerefTyped{},d =>
                  Correctness.all_q1_obj_certify(n,size,m,c,Checker.Q1DerefTypedX{d},x =>
                    Correctness.all_q0_obj_certify(n,size,m,c,Checker.Q0DerefTypedT{d,x},t =>
                      Correctness.imp_complete(Candidate.deref_bit(n,size,c,d,x,t),
                        Bool.and(Candidate.head_bit(n,size,c,d,x),
                          Checker.opt_head_bit(n,size,c,Core.row_target(n,m,d),t)),
                        hd => ren_dtyped_res(n,size,U,m,s,bij,root_v,c,d,x,t,hof,
                          dt(d,x,t,batch_deref_one(n,size,U,s,bij,root_v,c,dto,d,x,t,hd))))))))

def ren_root_cover_step(+n: Nat, +size: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +tables: DecidableTables<n,size>, +x: Index.At(size),
    hof: HeadOf(n,size,U,s,bij,root_v,encode(n,size,root_v,tables)),
    sp: Either<&1,&1,{x == root_v : Index.At(size)},
      &d: Index.At(n) ->
        (({d == Core.core_root(n,m) : Index.At(n)} -> Empty) &
         Structural.InHead(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,x))>) ->
    {Checker.eval_q1_obj(n,size,m,encode(n,size,root_v,tables),Checker.Q1RootCover{},x) == True{} : Bool}:
  match sp:
    case Inl{heq}:
      +c: Candidate.Candidate<n,size> = encode(n,size,root_v,tables)
      Core.or_left_true(Core.idx_eq(size,x,root_v),
        Checker.any_q0_decl(n,size,m,c,Checker.Q0NonRootHead{x}),
        Core.idx_eq_complete(size,x,root_v,heq))
    case Inr{(+d,(hne,hmem))}:
      +c: Candidate.Candidate<n,size> = encode(n,size,root_v,tables)
      Core.or_right_true(Core.idx_eq(size,x,root_v),
        Checker.any_q0_decl(n,size,m,c,Checker.Q0NonRootHead{x}),
        Correctness.any_q0_decl_complete(n,size,m,c,Checker.Q0NonRootHead{x},d,
          Lookup.and_join(Bool.not(Core.idx_eq(n,d,Core.core_root(n,m))),
            Candidate.head_bit(n,size,c,d,x),
            Correctness.idx_neq_not_eq(n,d,Core.core_root(n,m),hne),
            hof(d,x,hmem))))

def ren_rooted_check(+n: Nat, +size: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +tables: DecidableTables<n,size>,
    dec: DecidableConfig<n,size,U,s,bij,root_v,tables>,
    rooted: Structural.Rooted(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v)),
    +p1: Bool, hp1: {Candidate.head_bit(n,size,encode(n,size,root_v,tables),Core.core_root(n,m),root_v) == p1 : Bool},
    +p2: Bool, hp2: {Checker.all_q0_obj(n,size,m,encode(n,size,root_v,tables),Checker.Q0RootOnly{}) == p2 : Bool},
    +p3: Bool, hp3: {Checker.all_q0_decl(n,size,m,encode(n,size,root_v,tables),Checker.Q0RootNotOther{}) == p3 : Bool}) ->
    {Checker.check_rooted(n,size,m,encode(n,size,root_v,tables)) == True{} : Bool}:
  match dec:
    case DecidableConfig{hto,hof,cto,cof,dto,dof}:
      match rooted:
        case ((hroot_in,root_only),(no_nonroot,cover)):
          match p1:
            case False{}:
              +c: Candidate.Candidate<n,size> = encode(n,size,root_v,tables)
              Index.absurd({Checker.check_rooted(n,size,m,c) == True{} : Bool},
                Correctness.false_absurd(Candidate.head_bit(n,size,c,Core.core_root(n,m),root_v),
                  hp1,hof(Core.core_root(n,m),root_v,hroot_in)))
            case True{}:
              match p2:
                case False{}:
                  +c: Candidate.Candidate<n,size> = encode(n,size,root_v,tables)
                  Index.absurd({Checker.check_rooted(n,size,m,c) == True{} : Bool},
                    Correctness.false_absurd(Checker.all_q0_obj(n,size,m,c,Checker.Q0RootOnly{}),hp2,
                      Correctness.all_q0_obj_certify(n,size,m,c,Checker.Q0RootOnly{},x =>
                        Correctness.imp_complete(Candidate.head_bit(n,size,c,Core.core_root(n,m),x),
                          Core.idx_eq(size,x,root_v),
                          hx => Core.idx_eq_complete(size,x,root_v,
                            root_only(x,batch_head_one(n,size,U,s,bij,root_v,c,hto,Core.core_root(n,m),x,hx)))))))
                case True{}:
                  match p3:
                    case False{}:
                      +c: Candidate.Candidate<n,size> = encode(n,size,root_v,tables)
                      Index.absurd({Checker.check_rooted(n,size,m,c) == True{} : Bool},
                        Correctness.false_absurd(Checker.all_q0_decl(n,size,m,c,Checker.Q0RootNotOther{}),hp3,
                          Correctness.all_q0_decl_certify(n,size,m,c,Checker.Q0RootNotOther{},d =>
                            Correctness.imp_complete(Bool.not(Core.idx_eq(n,d,Core.core_root(n,m))),
                              Bool.not(Candidate.head_bit(n,size,c,d,root_v)),
                              hnot => Correctness.not_complete(Candidate.head_bit(n,size,c,d,root_v),
                                hd => no_nonroot(d,heq => Correctness.not_idx_eq_neq(n,d,Core.core_root(n,m),hnot,heq),
                                  batch_head_one(n,size,U,s,bij,root_v,c,hto,d,root_v,hd)))))))
                    case True{}:
                      +c: Candidate.Candidate<n,size> = encode(n,size,root_v,tables)
                      +q1: Bool = Candidate.head_bit(n,size,c,Core.core_root(n,m),root_v)
                      +q2: Bool = Checker.all_q0_obj(n,size,m,c,Checker.Q0RootOnly{})
                      +q3: Bool = Checker.all_q0_decl(n,size,m,c,Checker.Q0RootNotOther{})
                      +q4: Bool = Checker.all_q1_obj(n,size,m,c,Checker.Q1RootCover{})
                      Lookup.and_join(Bool.and(q1,q2),Bool.and(q3,q4),
                        Lookup.and_join(q1,q2,hp1,hp2),
                        Lookup.and_join(q3,q4,hp3,
                          Correctness.all_q1_obj_certify(n,size,m,c,Checker.Q1RootCover{},x =>
                            ren_root_cover_step(n,size,U,m,s,bij,root_v,tables,x,hof,cover(x)))))

def ren_inherits_opt(+n: Nat, +size: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +c: Candidate.Candidate<n,size>, +d: Index.At(n), +sup_opt: Maybe<&2,Index.At(n)>,
    +hsup: {Core.row_super(n,m,d) == sup_opt : Maybe<&2,Index.At(n)>},
    hto: BatchHeadTo(n,size,U,s,bij,root_v,c),
    hof: HeadOf(n,size,U,s,bij,root_v,c),
    inh_d: Structural.InheritsAt(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d)) ->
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
        Correctness.all_q0_obj_certify(n,size,m,c,Checker.Q0Inherits{d,sup},x =>
          Correctness.imp_complete(Candidate.head_bit(n,size,c,d,x),Candidate.head_bit(n,size,c,sup,x),
            hdx => hof(sup,x,inh_d(sup,hsup,x,batch_head_one(n,size,U,s,bij,root_v,c,hto,d,x,hdx))))))

def ren_inherits_check(+n: Nat, +size: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +tables: DecidableTables<n,size>,
    dec: DecidableConfig<n,size,U,s,bij,root_v,tables>,
    inh: Structural.Inherits(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v))) ->
    {Checker.check_inherits(n,size,m,encode(n,size,root_v,tables)) == True{} : Bool}:
  match dec:
    case DecidableConfig{hto,hof,cto,cof,dto,dof}:
      +c: Candidate.Candidate<n,size> = encode(n,size,root_v,tables)
      Correctness.all_q3_decl_certify(n,size,m,c,Checker.Q3Inherits{},d =>
        ren_inherits_opt(n,size,U,m,s,bij,root_v,c,d,Core.row_super(n,m,d),{==},hto,hof,inh(d)))

def ren_abs_cover_wit(+n: Nat, +size: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +c: Candidate.Candidate<n,size>, +d: Index.At(n), +x: Index.At(size),
    hof: HeadOf(n,size,U,s,bij,root_v,c),
    wit: &e: Index.At(n) ->
      ({Core.row_super(n,m,e) == Some{d} : Maybe<&2,Index.At(n)>} &
       Structural.InHead(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),e,x))) ->
    {Checker.any_q0_decl(n,size,m,c,Checker.Q0AbstractSub{d,x}) == True{} : Bool}:
  match wit:
    case (+e,(hsup,hmem)):
      Correctness.any_q0_decl_complete(n,size,m,c,Checker.Q0AbstractSub{d,x},e,
        Lookup.and_join(Core.opt_idx_eq(n,Core.row_super(n,m,e),Some{d}),
          Candidate.head_bit(n,size,c,e,x),
          Core.opt_idx_eq_complete(n,Core.row_super(n,m,e),Some{d},hsup),
          hof(e,x,hmem)))

def ren_abs_disj_use(+n: Nat, +size: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +d: Index.At(n), +e1: Index.At(n), +e2: Index.At(n), +x: Index.At(size),
    he1: {Core.row_super(n,m,e1) == Some{d} : Maybe<&2,Index.At(n)>},
    he2: {Core.row_super(n,m,e2) == Some{d} : Maybe<&2,Index.At(n)>},
    hne: {e1 == e2 : Index.At(n)} -> Empty,
    disj: Structural.AbstractDisjointAt(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d),
    pair: Finite.Cell<
      Structural.InHead(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),e1,x),
      Structural.InHead(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),e2,x)>) -> Empty:
  match pair:
    case Finite.Cell{h1,h2}: disj(e1,e2,he1,he2,hne,x,h1,h2)

def ren_abs_pair(+n: Nat, +size: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +c: Candidate.Candidate<n,size>, +d: Index.At(n),
    hto: BatchHeadTo(n,size,U,s,bij,root_v,c),
    hof: HeadOf(n,size,U,s,bij,root_v,c),
    pair: Structural.AbstractCoverAt(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d) &
      Structural.AbstractDisjointAt(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d),
    +bcov: Bool, hbcov: {Checker.all_q1_obj(n,size,m,c,Checker.Q1AbstractCover{d}) == bcov : Bool}) ->
    {Bool.and(Checker.all_q1_obj(n,size,m,c,Checker.Q1AbstractCover{d}),
       Checker.all_q2_decl(n,size,m,c,Checker.Q2AbstractDisjE1{d})) == True{} : Bool}:
  match pair:
    case (cov,disj):
      match bcov:
        case False{}:
          Index.absurd(
            {Bool.and(Checker.all_q1_obj(n,size,m,c,Checker.Q1AbstractCover{d}),
               Checker.all_q2_decl(n,size,m,c,Checker.Q2AbstractDisjE1{d})) == True{} : Bool},
            Correctness.false_absurd(Checker.all_q1_obj(n,size,m,c,Checker.Q1AbstractCover{d}),hbcov,
              Correctness.all_q1_obj_certify(n,size,m,c,Checker.Q1AbstractCover{d},x =>
                Correctness.imp_complete(Candidate.head_bit(n,size,c,d,x),
                  Checker.any_q0_decl(n,size,m,c,Checker.Q0AbstractSub{d,x}),
                  hdx => ren_abs_cover_wit(n,size,U,m,s,bij,root_v,c,d,x,hof,
                    cov(x,batch_head_one(n,size,U,s,bij,root_v,c,hto,d,x,hdx)))))))
        case True{}:
          Lookup.and_join(
            Checker.all_q1_obj(n,size,m,c,Checker.Q1AbstractCover{d}),
            Checker.all_q2_decl(n,size,m,c,Checker.Q2AbstractDisjE1{d}),
            hbcov,
            Correctness.all_q2_decl_certify(n,size,m,c,Checker.Q2AbstractDisjE1{d},e1 =>
              Correctness.imp_complete(Core.opt_idx_eq(n,Core.row_super(n,m,e1),Some{d}),
                Checker.all_q1_decl(n,size,m,c,Checker.Q1AbstractDisjE2{d,e1}),
                he1 => Correctness.all_q1_decl_certify(n,size,m,c,Checker.Q1AbstractDisjE2{d,e1},e2 =>
                  Correctness.imp_complete(
                    Bool.and(Core.opt_idx_eq(n,Core.row_super(n,m,e2),Some{d}),Bool.not(Core.idx_eq(n,e1,e2))),
                    Checker.all_q0_obj(n,size,m,c,Checker.Q0DisjPair{e1,e2}),
                    h2 => Correctness.all_q0_obj_certify(n,size,m,c,Checker.Q0DisjPair{e1,e2},x =>
                      Correctness.not_complete(
                        Bool.and(Candidate.head_bit(n,size,c,e1,x),Candidate.head_bit(n,size,c,e2,x)),
                        hb => ren_abs_disj_use(n,size,U,m,s,bij,root_v,d,e1,e2,x,
                          Core.opt_idx_eq_sound(n,Core.row_super(n,m,e1),Some{d},he1),
                          Core.opt_idx_eq_sound(n,Core.row_super(n,m,e2),Some{d},
                            Lookup.and_left(Core.opt_idx_eq(n,Core.row_super(n,m,e2),Some{d}),
                              Bool.not(Core.idx_eq(n,e1,e2)),h2)),
                          heq => Correctness.not_idx_eq_neq(n,e1,e2,
                            Lookup.and_right(Core.opt_idx_eq(n,Core.row_super(n,m,e2),Some{d}),
                              Bool.not(Core.idx_eq(n,e1,e2)),h2),heq),
                          disj,
                          batch_head_two(n,size,U,s,bij,root_v,c,hto,
                            e1,x,Lookup.and_left(Candidate.head_bit(n,size,c,e1,x),
                              Candidate.head_bit(n,size,c,e2,x),hb),
                            e2,x,Lookup.and_right(Candidate.head_bit(n,size,c,e1,x),
                              Candidate.head_bit(n,size,c,e2,x),hb))))))))))

def ren_abstracts_flag(+n: Nat, +size: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +c: Candidate.Candidate<n,size>, +d: Index.At(n),
    +b: Bool, +hb: {Core.row_abstract(n,m,d) == b : Bool},
    hto: BatchHeadTo(n,size,U,s,bij,root_v,c),
    hof: HeadOf(n,size,U,s,bij,root_v,c),
    abs: Structural.Abstracts(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v))) ->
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
        ren_abs_pair(n,size,U,m,s,bij,root_v,c,d,hto,hof,abs(d,hb),
          Checker.all_q1_obj(n,size,m,c,Checker.Q1AbstractCover{d}),{==}))

def ren_abstracts_check(+n: Nat, +size: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +tables: DecidableTables<n,size>,
    dec: DecidableConfig<n,size,U,s,bij,root_v,tables>,
    abs: Structural.Abstracts(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v))) ->
    {Checker.check_abstracts(n,size,m,encode(n,size,root_v,tables)) == True{} : Bool}:
  match dec:
    case DecidableConfig{hto,hof,cto,cof,dto,dof}:
      +c: Candidate.Candidate<n,size> = encode(n,size,root_v,tables)
      Correctness.all_q3_decl_certify(n,size,m,c,Checker.Q3Abstracts{},d =>
        ren_abstracts_flag(n,size,U,m,s,bij,root_v,c,d,Core.row_abstract(n,m,d),{==},hto,hof,abs))

def ren_uniq_par_use(+n: Nat, +size: Nat, -U: Data, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +d: Index.At(n), +x: Index.At(size), +p1: Index.At(size), +p2: Index.At(size),
    uniq: @+a: Index.At(size) -> @+b: Index.At(size) ->
      Structural.InContains(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,a,x) ->
      Structural.InContains(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,b,x) ->
      {a == b : Index.At(size)},
    pair: Finite.Cell<
      Structural.InContains(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p1,x),
      Structural.InContains(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p2,x)>) ->
    {Core.idx_eq(size,p1,p2) == True{} : Bool}:
  match pair:
    case Finite.Cell{h1,h2}: Core.idx_eq_complete(size,p1,p2,uniq(p1,p2,h1,h2))

def ren_parents_up(+n: Nat, +size: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +c: Candidate.Candidate<n,size>, +d: Index.At(n), +x: Index.At(size),
    cto: BatchContainsTo(n,size,U,s,bij,root_v,c),
    cof: ContainsOf(n,size,U,s,bij,root_v,c),
    up: Structural.UniqueParent(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,x)) ->
    {Bool.and(Checker.any_q0_obj(n,size,m,c,Checker.Q0HasParent{d,x}),
       Checker.all_q1_obj(n,size,m,c,Checker.Q1UniqueParent1{d,x})) == True{} : Bool}:
  match up:
    case (+p,(hcont,uniq)):
      Lookup.and_join(
        Checker.any_q0_obj(n,size,m,c,Checker.Q0HasParent{d,x}),
        Checker.all_q1_obj(n,size,m,c,Checker.Q1UniqueParent1{d,x}),
        Correctness.any_q0_obj_complete(n,size,m,c,Checker.Q0HasParent{d,x},p,cof(d,p,x,hcont)),
        Correctness.all_q1_obj_certify(n,size,m,c,Checker.Q1UniqueParent1{d,x},p1 =>
          Correctness.imp_complete(Candidate.contains_bit(n,size,c,d,p1,x),
            Checker.all_q0_obj(n,size,m,c,Checker.Q0UniqueParent2{d,x,p1}),
            hp1 => Correctness.all_q0_obj_certify(n,size,m,c,Checker.Q0UniqueParent2{d,x,p1},p2 =>
              Correctness.imp_complete(Candidate.contains_bit(n,size,c,d,p2,x),Core.idx_eq(size,p1,p2),
                hp2 => ren_uniq_par_use(n,size,U,s,bij,root_v,d,x,p1,p2,uniq,
                  batch_contains_two(n,size,U,s,bij,root_v,c,cto,d,p1,x,hp1,d,p2,x,hp2)))))))

def ren_parents_opt(+n: Nat, +size: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +c: Candidate.Candidate<n,size>, +d: Index.At(n), +par_opt: Maybe<&2,Index.At(n)>,
    +hpar: {Core.row_parent(n,m,d) == par_opt : Maybe<&2,Index.At(n)>},
    hto: BatchHeadTo(n,size,U,s,bij,root_v,c),
    cto: BatchContainsTo(n,size,U,s,bij,root_v,c),
    cof: ContainsOf(n,size,U,s,bij,root_v,c),
    pars: Structural.Parents(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v))) ->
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
        Correctness.all_q2_obj_certify(n,size,m,c,Checker.Q2ParentsX{d},x =>
          Correctness.imp_complete(Candidate.head_bit(n,size,c,d,x),
            Bool.and(Checker.any_q0_obj(n,size,m,c,Checker.Q0HasParent{d,x}),
              Checker.all_q1_obj(n,size,m,c,Checker.Q1UniqueParent1{d,x})),
            hdx => ren_parents_up(n,size,U,m,s,bij,root_v,c,d,x,cto,cof,
              pars(d,par_d,hpar,x,batch_head_one(n,size,U,s,bij,root_v,c,hto,d,x,hdx))))))

def ren_parents_check(+n: Nat, +size: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +tables: DecidableTables<n,size>,
    dec: DecidableConfig<n,size,U,s,bij,root_v,tables>,
    pars: Structural.Parents(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v))) ->
    {Checker.check_parents(n,size,m,encode(n,size,root_v,tables)) == True{} : Bool}:
  match dec:
    case DecidableConfig{hto,hof,cto,cof,dto,dof}:
      +c: Candidate.Candidate<n,size> = encode(n,size,root_v,tables)
      Correctness.all_q3_decl_certify(n,size,m,c,Checker.Q3Parents{},d =>
        ren_parents_opt(n,size,U,m,s,bij,root_v,c,d,Core.row_parent(n,m,d),{==},hto,cto,cof,pars))

def ren_uniq_der_use(+n: Nat, +size: Nat, -U: Data, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +d: Index.At(n), +x: Index.At(size), +t1: Index.At(size), +t2: Index.At(size),
    uniq: @+a: Index.At(size) -> @+b: Index.At(size) ->
      Structural.InDeref(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,x,a) ->
      Structural.InDeref(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,x,b) ->
      {a == b : Index.At(size)},
    pair: Finite.Cell<
      Structural.InDeref(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,x,t1),
      Structural.InDeref(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,x,t2)>) ->
    {Core.idx_eq(size,t1,t2) == True{} : Bool}:
  match pair:
    case Finite.Cell{h1,h2}: Core.idx_eq_complete(size,t1,t2,uniq(t1,t2,h1,h2))

def ren_references_ud(+n: Nat, +size: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +c: Candidate.Candidate<n,size>, +d: Index.At(n), +x: Index.At(size),
    dto: BatchDerefTo(n,size,U,s,bij,root_v,c),
    dof: DerefOf(n,size,U,s,bij,root_v,c),
    ud: Structural.UniqueDeref(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,x)) ->
    {Bool.and(Checker.any_q0_obj(n,size,m,c,Checker.Q0HasDeref{d,x}),
       Checker.all_q1_obj(n,size,m,c,Checker.Q1UniqueDeref1{d,x})) == True{} : Bool}:
  match ud:
    case (+t,(hder,uniq)):
      Lookup.and_join(
        Checker.any_q0_obj(n,size,m,c,Checker.Q0HasDeref{d,x}),
        Checker.all_q1_obj(n,size,m,c,Checker.Q1UniqueDeref1{d,x}),
        Correctness.any_q0_obj_complete(n,size,m,c,Checker.Q0HasDeref{d,x},t,dof(d,x,t,hder)),
        Correctness.all_q1_obj_certify(n,size,m,c,Checker.Q1UniqueDeref1{d,x},t1 =>
          Correctness.imp_complete(Candidate.deref_bit(n,size,c,d,x,t1),
            Checker.all_q0_obj(n,size,m,c,Checker.Q0UniqueDeref2{d,x,t1}),
            ht1 => Correctness.all_q0_obj_certify(n,size,m,c,Checker.Q0UniqueDeref2{d,x,t1},t2 =>
              Correctness.imp_complete(Candidate.deref_bit(n,size,c,d,x,t2),Core.idx_eq(size,t1,t2),
                ht2 => ren_uniq_der_use(n,size,U,s,bij,root_v,d,x,t1,t2,uniq,
                  batch_deref_two(n,size,U,s,bij,root_v,c,dto,d,x,t1,ht1,d,x,t2,ht2)))))))

def ren_references_opt(+n: Nat, +size: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +c: Candidate.Candidate<n,size>, +d: Index.At(n), +tgt_opt: Maybe<&2,Index.At(n)>,
    +htgt: {Core.row_target(n,m,d) == tgt_opt : Maybe<&2,Index.At(n)>},
    hto: BatchHeadTo(n,size,U,s,bij,root_v,c),
    dto: BatchDerefTo(n,size,U,s,bij,root_v,c),
    dof: DerefOf(n,size,U,s,bij,root_v,c),
    refs: Structural.References(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v))) ->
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
        Correctness.all_q2_obj_certify(n,size,m,c,Checker.Q2ReferencesX{d},x =>
          Correctness.imp_complete(Candidate.head_bit(n,size,c,d,x),
            Bool.and(Checker.any_q0_obj(n,size,m,c,Checker.Q0HasDeref{d,x}),
              Checker.all_q1_obj(n,size,m,c,Checker.Q1UniqueDeref1{d,x})),
            hdx => ren_references_ud(n,size,U,m,s,bij,root_v,c,d,x,dto,dof,
              refs(d,tgt_d,htgt,x,batch_head_one(n,size,U,s,bij,root_v,c,hto,d,x,hdx))))))

def ren_references_check(+n: Nat, +size: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +tables: DecidableTables<n,size>,
    dec: DecidableConfig<n,size,U,s,bij,root_v,tables>,
    refs: Structural.References(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v))) ->
    {Checker.check_references(n,size,m,encode(n,size,root_v,tables)) == True{} : Bool}:
  match dec:
    case DecidableConfig{hto,hof,cto,cof,dto,dof}:
      +c: Candidate.Candidate<n,size> = encode(n,size,root_v,tables)
      Correctness.all_q3_decl_certify(n,size,m,c,Checker.Q3References{},d =>
        ren_references_opt(n,size,U,m,s,bij,root_v,c,d,Core.row_target(n,m,d),{==},hto,dto,dof,refs))

def ren_keys_apply_pairs(+n: Nat, +size: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +d: Index.At(n),
    +hk: {FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d)) == Syntax.ReferenceSet{} : Syntax.DeclKind},
    +p: Index.At(size), +t: Index.At(size), +x: Index.At(size), +y: Index.At(size),
    keys: Structural.Keys(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v)),
    hs: Finite.Cell<
      Structural.InHead(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,x),
      Structural.InHead(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,y)>,
    cs: Finite.Cell<
      Structural.InContains(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p,x),
      Structural.InContains(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p,y)>,
    ds: Finite.Cell<
      Structural.InDeref(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,x,t),
      Structural.InDeref(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,y,t)>) ->
    {Core.idx_eq(size,x,y) == True{} : Bool}:
  match hs:
    case Finite.Cell{hx,hy}:
      match cs:
        case Finite.Cell{hpx,hpy}:
          match ds:
            case Finite.Cell{hxt,hyt}:
              Core.idx_eq_complete(size,x,y,
                Structural.keys_apply(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),
                  keys,d,hk,p,t,x,y,hx,hy,hpx,hxt,hpy,hyt))

def ren_keys_wits(+n: Nat, +size: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +c: Candidate.Candidate<n,size>, +d: Index.At(n),
    +hk: {FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d)) == Syntax.ReferenceSet{} : Syntax.DeclKind},
    +x: Index.At(size), +y: Index.At(size),
    +hx: {Candidate.head_bit(n,size,c,d,x) == True{} : Bool},
    +hy: {Candidate.head_bit(n,size,c,d,y) == True{} : Bool},
    wp: Correctness.Q0ObjWit<n,size,m,c,Checker.Q0SameParent{d,x,y}>,
    wt: Correctness.Q0ObjWit<n,size,m,c,Checker.Q0SameDeref{d,x,y}>,
    hto: BatchHeadTo(n,size,U,s,bij,root_v,c),
    cto: BatchContainsTo(n,size,U,s,bij,root_v,c),
    dto: BatchDerefTo(n,size,U,s,bij,root_v,c),
    keys: Structural.Keys(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v))) ->
    {Core.idx_eq(size,x,y) == True{} : Bool}:
  match wp:
    case Correctness.Q0ObjWit{p,hp}:
      match wt:
        case Correctness.Q0ObjWit{t,ht}:
          +p: Index.At(size) = p
          +t: Index.At(size) = t
          +hp: {Checker.eval_q0_obj(n,size,m,c,Checker.Q0SameParent{d,x,y},p) == True{} : Bool} = hp
          +ht: {Checker.eval_q0_obj(n,size,m,c,Checker.Q0SameDeref{d,x,y},t) == True{} : Bool} = ht
          ren_keys_apply_pairs(n,size,U,m,s,bij,root_v,d,hk,p,t,x,y,keys,
            batch_head_two(n,size,U,s,bij,root_v,c,hto,d,x,hx,d,y,hy),
            batch_contains_two(n,size,U,s,bij,root_v,c,cto,
              d,p,x,Lookup.and_left(Candidate.contains_bit(n,size,c,d,p,x),Candidate.contains_bit(n,size,c,d,p,y),hp),
              d,p,y,Lookup.and_right(Candidate.contains_bit(n,size,c,d,p,x),Candidate.contains_bit(n,size,c,d,p,y),hp)),
            batch_deref_two(n,size,U,s,bij,root_v,c,dto,
              d,x,t,Lookup.and_left(Candidate.deref_bit(n,size,c,d,x,t),Candidate.deref_bit(n,size,c,d,y,t),ht),
              d,y,t,Lookup.and_right(Candidate.deref_bit(n,size,c,d,x,t),Candidate.deref_bit(n,size,c,d,y,t),ht)))

def ren_keys_ref(+n: Nat, +size: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +c: Candidate.Candidate<n,size>, +d: Index.At(n), +r: FamilyRef.Reference<Index.At(n)>,
    +hr: {Core.row_ref(n,m,d) == r : FamilyRef.Reference<Index.At(n)>},
    hto: BatchHeadTo(n,size,U,s,bij,root_v,c),
    cto: BatchContainsTo(n,size,U,s,bij,root_v,c),
    dto: BatchDerefTo(n,size,U,s,bij,root_v,c),
    keys: Structural.Keys(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v))) ->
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
        Correctness.all_q2_obj_certify(n,size,m,c,Checker.Q2KeyX{d},x =>
          Correctness.imp_complete(Candidate.head_bit(n,size,c,d,x),
            Checker.all_q1_obj(n,size,m,c,Checker.Q1KeyY{d,x}),
            hx => Correctness.all_q1_obj_certify(n,size,m,c,Checker.Q1KeyY{d,x},y =>
              Correctness.imp_complete(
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
                  ren_keys_wits(n,size,U,m,s,bij,root_v,c,d,hk,x,y,hx,hy,
                    Correctness.any_q0_obj_witness(n,size,m,c,Checker.Q0SameParent{d,x,y},
                      Lookup.and_left(Checker.any_q0_obj(n,size,m,c,Checker.Q0SameParent{d,x,y}),
                        Checker.any_q0_obj(n,size,m,c,Checker.Q0SameDeref{d,x,y}),hpd)),
                    Correctness.any_q0_obj_witness(n,size,m,c,Checker.Q0SameDeref{d,x,y},
                      Lookup.and_right(Checker.any_q0_obj(n,size,m,c,Checker.Q0SameParent{d,x,y}),
                        Checker.any_q0_obj(n,size,m,c,Checker.Q0SameDeref{d,x,y}),hpd)),
                    hto,cto,dto,keys)
                ))))))

def ren_keys_check(+n: Nat, +size: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +tables: DecidableTables<n,size>,
    dec: DecidableConfig<n,size,U,s,bij,root_v,tables>,
    keys: Structural.Keys(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v))) ->
    {Checker.check_keys(n,size,m,encode(n,size,root_v,tables)) == True{} : Bool}:
  match dec:
    case DecidableConfig{hto,hof,cto,cof,dto,dof}:
      +c: Candidate.Candidate<n,size> = encode(n,size,root_v,tables)
      Correctness.all_q3_decl_certify(n,size,m,c,Checker.Q3Keys{},d =>
        ren_keys_ref(n,size,U,m,s,bij,root_v,c,d,Core.row_ref(n,m,d),{==},hto,cto,dto,keys))

def range_upper_to_bool(-H: Data, -I: Data, +key: Fn.Code<H,I>, +k: Nat, +hi: Builtin.Upper,
    emb_of_idx: Embedding.Embedding<Index.At(k),H,Index.At(k),I,Fn.identity(Index.At(k)),key>,
    hi_bound: Range.Upper(H,I,key,hi)) -> {Count.count_upper_bool(k,hi) == True{} : Bool}:
  match hi:
    case Builtin.Unbounded{}: {==}
    case Builtin.Finite{u}:
      Core.le_to_bool(k,u,
        FiniteEmbedding.to_le(k,u,
          Embedding.trans(Index.At(k),H,Index.At(u),Index.At(k),I,Index.At(u),
            Fn.identity(Index.At(k)),key,Fn.identity(Index.At(u)),emb_of_idx,hi_bound)))

def range_in_to_count_bool(-H: Data, -I: Data, +key: Fn.Code<H,I>, +k: Nat, +r: Builtin.Range,
    emb_to_idx: Embedding.Embedding<H,Index.At(k),I,Index.At(k),key,Fn.identity(Index.At(k))>,
    emb_of_idx: Embedding.Embedding<Index.At(k),H,Index.At(k),I,Fn.identity(Index.At(k)),key>,
    bounds: Range.InRange(H,I,key,r)) -> {Count.count_in_range_bool(r,k) == True{} : Bool}:
  match r:
    case Builtin.Range{lo,hi}:
      match bounds:
        case (lo_emb,hi_bound):
          +hle_lo: Order.LE(lo,k) =
            FiniteEmbedding.to_le(lo,k,
              Embedding.trans(Index.At(lo),H,Index.At(k),Index.At(lo),I,Index.At(k),
                Fn.identity(Index.At(lo)),key,Fn.identity(Index.At(k)),lo_emb,emb_to_idx))
          Lookup.and_join(DecideWF.is_le_nat(lo,k),Count.count_upper_bool(k,hi),
            Core.le_to_bool(lo,k,hle_lo),
            range_upper_to_bool(H,I,key,k,hi,emb_of_idx,hi_bound))

def ren_mult_opt(+n: Nat, +size: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +c: Candidate.Candidate<n,size>, +d: Index.At(n), +par_opt: Maybe<&2,Index.At(n)>,
    +hpar: {Core.row_parent(n,m,d) == par_opt : Maybe<&2,Index.At(n)>},
    hto: BatchHeadTo(n,size,U,s,bij,root_v,c),
    cto: BatchContainsTo(n,size,U,s,bij,root_v,c),
    cof: ContainsOf(n,size,U,s,bij,root_v,c),
    mults: Structural.Multiplicities(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v))) ->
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
        Correctness.all_q0_obj_certify(n,size,m,c,Checker.Q0Mult{d,par_d},p =>
          Correctness.imp_complete(Candidate.head_bit(n,size,c,par_d,p),
            Count.count_in_range_bool(Core.row_mult(n,m,d),Count.contains_count(n,size,c,d,p)),
            hp => range_in_to_count_bool(
              Structural.ContainsFiber<n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>,
              Index.At(size),
              Structural.contains_fiber_key(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p),
              Count.contains_count(n,size,c,d,p),Core.row_mult(n,m,d),
              cf_to_idx_emb(n,size,U,s,bij,root_v,c,d,p,cof),
              idx_to_cf_emb(n,size,U,s,bij,root_v,c,d,p,cto),
              mults(d,par_d,hpar,p,batch_head_one(n,size,U,s,bij,root_v,c,hto,par_d,p,hp))))))

def ren_mult_check(+n: Nat, +size: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +tables: DecidableTables<n,size>,
    dec: DecidableConfig<n,size,U,s,bij,root_v,tables>,
    mults: Structural.Multiplicities(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v))) ->
    {Checker.check_multiplicities(n,size,m,encode(n,size,root_v,tables)) == True{} : Bool}:
  match dec:
    case DecidableConfig{hto,hof,cto,cof,dto,dof}:
      +c: Candidate.Candidate<n,size> = encode(n,size,root_v,tables)
      Correctness.all_q3_decl_certify(n,size,m,c,Checker.Q3Multiplicities{},d =>
        ren_mult_opt(n,size,U,m,s,bij,root_v,c,d,Core.row_parent(n,m,d),{==},hto,cto,cof,mults))

def ren_groups_flag(+n: Nat, +size: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +c: Candidate.Candidate<n,size>, +d: Index.At(n),
    +b: Bool, +hb: {Core.row_abstract(n,m,d) == b : Bool},
    hto: BatchHeadTo(n,size,U,s,bij,root_v,c),
    cto: BatchContainsTo(n,size,U,s,bij,root_v,c),
    cof: ContainsOf(n,size,U,s,bij,root_v,c),
    grps: Structural.Groups(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v))) ->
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
        Correctness.all_q0_obj_certify(n,size,m,c,Checker.Q0Group{d},p =>
          Correctness.imp_complete(Candidate.head_bit(n,size,c,d,p),
            Count.count_in_range_bool(Core.group_at(n,m,d),Count.child_count(n,size,m,c,d,p)),
            hp => range_in_to_count_bool(
              Structural.ChildFiber<n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>,
              Index.At(size),
              Structural.child_fiber_key(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p),
              Count.child_count(n,size,m,c,d,p),Core.group_at(n,m,d),
              chf_to_idx_emb(n,size,U,m,s,bij,root_v,c,d,p,cof),
              idx_to_chf_emb(n,size,U,m,s,bij,root_v,c,d,p,cto),
              grps(d,hb,p,batch_head_one(n,size,U,s,bij,root_v,c,hto,d,p,hp))))))

def ren_groups_check(+n: Nat, +size: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +tables: DecidableTables<n,size>,
    dec: DecidableConfig<n,size,U,s,bij,root_v,tables>,
    grps: Structural.Groups(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v))) ->
    {Checker.check_groups(n,size,m,encode(n,size,root_v,tables)) == True{} : Bool}:
  match dec:
    case DecidableConfig{hto,hof,cto,cof,dto,dof}:
      +c: Candidate.Candidate<n,size> = encode(n,size,root_v,tables)
      Correctness.all_q3_decl_certify(n,size,m,c,Checker.Q3Groups{},d =>
        ren_groups_flag(n,size,U,m,s,bij,root_v,c,d,Core.row_abstract(n,m,d),{==},hto,cto,cof,grps))

def ren_dd_use(+n: Nat, +size: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +d: Index.At(n), +e: Index.At(n), +x: Index.At(size),
    hf_de: {Core.decide_ancestor(n,m,d,e) == False{} : Bool},
    hf_ed: {Core.decide_ancestor(n,m,e,d) == False{} : Bool},
    dd: Structural.DeclarationDisjoint(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v)),
    pair: Finite.Cell<
      Structural.InHead(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,x),
      Structural.InHead(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),e,x)>) -> Empty:
  match pair:
    case Finite.Cell{hd,he}:
      Correctness.decl_disj_complete_cmp(n,m,d,e,hf_de,hf_ed,dd(d,e,x,hd,he))

def ren_dd_step(+n: Nat, +size: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +c: Candidate.Candidate<n,size>, +d: Index.At(n), +e: Index.At(n),
    +bde: Bool, +hde: {Core.decide_ancestor(n,m,d,e) == bde : Bool},
    +bed: Bool, +hed: {Core.decide_ancestor(n,m,e,d) == bed : Bool},
    hto: BatchHeadTo(n,size,U,s,bij,root_v,c),
    dd: Structural.DeclarationDisjoint(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v))) ->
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
            Correctness.all_q0_obj_certify(n,size,m,c,Checker.Q0DisjPair{d,e},x =>
              Correctness.not_complete(
                Bool.and(Candidate.head_bit(n,size,c,d,x),Candidate.head_bit(n,size,c,e,x)),
                hb => ren_dd_use(n,size,U,m,s,bij,root_v,d,e,x,hde,hed,dd,
                  batch_head_two(n,size,U,s,bij,root_v,c,hto,
                    d,x,Lookup.and_left(Candidate.head_bit(n,size,c,d,x),Candidate.head_bit(n,size,c,e,x),hb),
                    e,x,Lookup.and_right(Candidate.head_bit(n,size,c,d,x),Candidate.head_bit(n,size,c,e,x),hb))))))

def ren_dd_check(+n: Nat, +size: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +tables: DecidableTables<n,size>,
    dec: DecidableConfig<n,size,U,s,bij,root_v,tables>,
    dd: Structural.DeclarationDisjoint(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v))) ->
    {Checker.check_declaration_disjoint(n,size,m,encode(n,size,root_v,tables)) == True{} : Bool}:
  match dec:
    case DecidableConfig{hto,hof,cto,cof,dto,dof}:
      +c: Candidate.Candidate<n,size> = encode(n,size,root_v,tables)
      Correctness.all_q3_decl_certify(n,size,m,c,Checker.Q3DeclDisjoint{},d =>
        Correctness.all_q1_decl_certify(n,size,m,c,Checker.Q1DeclDisjE{d},e =>
          ren_dd_step(n,size,U,m,s,bij,root_v,c,d,e,
            Core.decide_ancestor(n,m,d,e),{==},Core.decide_ancestor(n,m,e,d),{==},hto,dd)))

def ren_sat_to_check_go(+n: Nat, +size: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +tables: DecidableTables<n,size>,
    +b1: Bool, h1: {Checker.check_typed(n,size,m,encode(n,size,root_v,tables)) == b1 : Bool},
    +b2: Bool, h2: {Checker.check_rooted(n,size,m,encode(n,size,root_v,tables)) == b2 : Bool},
    +b3: Bool, h3: {Checker.check_inherits(n,size,m,encode(n,size,root_v,tables)) == b3 : Bool},
    +b4: Bool, h4: {Checker.check_abstracts(n,size,m,encode(n,size,root_v,tables)) == b4 : Bool},
    +b5: Bool, h5: {Checker.check_parents(n,size,m,encode(n,size,root_v,tables)) == b5 : Bool},
    +b6: Bool, h6: {Checker.check_references(n,size,m,encode(n,size,root_v,tables)) == b6 : Bool},
    +b7: Bool, h7: {Checker.check_keys(n,size,m,encode(n,size,root_v,tables)) == b7 : Bool},
    +b8: Bool, h8: {Checker.check_multiplicities(n,size,m,encode(n,size,root_v,tables)) == b8 : Bool},
    +b9: Bool, h9: {Checker.check_groups(n,size,m,encode(n,size,root_v,tables)) == b9 : Bool},
    +b10: Bool, h10: {Checker.check_declaration_disjoint(n,size,m,encode(n,size,root_v,tables)) == b10 : Bool},
    dec: DecidableConfig<n,size,U,s,bij,root_v,tables>,
    ty: Structural.Typed(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v)),
    ro: Structural.Rooted(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v)),
    inh: Structural.Inherits(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v)),
    abs_c: Structural.Abstracts(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v)),
    pa: Structural.Parents(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v)),
    re: Structural.References(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v)),
    ke: Structural.Keys(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v)),
    mu: Structural.Multiplicities(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v)),
    gr: Structural.Groups(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v)),
    dd: Structural.DeclarationDisjoint(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v))) ->
    {Checker.check_occ(n,size,m,encode(n,size,root_v,tables)) == True{} : Bool}:
  match b1:
    case False{}:
      +c: Candidate.Candidate<n,size> = encode(n,size,root_v,tables)
      Index.absurd({Checker.check_occ(n,size,m,c) == True{} : Bool},
        Correctness.false_absurd(Checker.check_typed(n,size,m,c),h1,
          ren_typed_check(n,size,U,m,s,bij,root_v,tables,dec,ty,
            Checker.all_q3_decl(n,size,m,c,Checker.Q3ContainsTyped{}),{==})))
    case True{}:
      match b2:
        case False{}:
          +c: Candidate.Candidate<n,size> = encode(n,size,root_v,tables)
          Index.absurd({Checker.check_occ(n,size,m,c) == True{} : Bool},
            Correctness.false_absurd(Checker.check_rooted(n,size,m,c),h2,
              ren_rooted_check(n,size,U,m,s,bij,root_v,tables,dec,ro,
                Candidate.head_bit(n,size,c,Core.core_root(n,m),root_v),{==},
                Checker.all_q0_obj(n,size,m,c,Checker.Q0RootOnly{}),{==},
                Checker.all_q0_decl(n,size,m,c,Checker.Q0RootNotOther{}),{==})))
        case True{}:
          match b3:
            case False{}:
              +c: Candidate.Candidate<n,size> = encode(n,size,root_v,tables)
              Index.absurd({Checker.check_occ(n,size,m,c) == True{} : Bool},
                Correctness.false_absurd(Checker.check_inherits(n,size,m,c),h3,
                  ren_inherits_check(n,size,U,m,s,bij,root_v,tables,dec,inh)))
            case True{}:
              match b4:
                case False{}:
                  +c: Candidate.Candidate<n,size> = encode(n,size,root_v,tables)
                  Index.absurd({Checker.check_occ(n,size,m,c) == True{} : Bool},
                    Correctness.false_absurd(Checker.check_abstracts(n,size,m,c),h4,
                      ren_abstracts_check(n,size,U,m,s,bij,root_v,tables,dec,abs_c)))
                case True{}:
                  match b5:
                    case False{}:
                      +c: Candidate.Candidate<n,size> = encode(n,size,root_v,tables)
                      Index.absurd({Checker.check_occ(n,size,m,c) == True{} : Bool},
                        Correctness.false_absurd(Checker.check_parents(n,size,m,c),h5,
                          ren_parents_check(n,size,U,m,s,bij,root_v,tables,dec,pa)))
                    case True{}:
                      match b6:
                        case False{}:
                          +c: Candidate.Candidate<n,size> = encode(n,size,root_v,tables)
                          Index.absurd({Checker.check_occ(n,size,m,c) == True{} : Bool},
                            Correctness.false_absurd(Checker.check_references(n,size,m,c),h6,
                              ren_references_check(n,size,U,m,s,bij,root_v,tables,dec,re)))
                        case True{}:
                          match b7:
                            case False{}:
                              +c: Candidate.Candidate<n,size> = encode(n,size,root_v,tables)
                              Index.absurd({Checker.check_occ(n,size,m,c) == True{} : Bool},
                                Correctness.false_absurd(Checker.check_keys(n,size,m,c),h7,
                                  ren_keys_check(n,size,U,m,s,bij,root_v,tables,dec,ke)))
                            case True{}:
                              match b8:
                                case False{}:
                                  +c: Candidate.Candidate<n,size> = encode(n,size,root_v,tables)
                                  Index.absurd({Checker.check_occ(n,size,m,c) == True{} : Bool},
                                    Correctness.false_absurd(Checker.check_multiplicities(n,size,m,c),h8,
                                      ren_mult_check(n,size,U,m,s,bij,root_v,tables,dec,mu)))
                                case True{}:
                                  match b9:
                                    case False{}:
                                      +c: Candidate.Candidate<n,size> = encode(n,size,root_v,tables)
                                      Index.absurd({Checker.check_occ(n,size,m,c) == True{} : Bool},
                                        Correctness.false_absurd(Checker.check_groups(n,size,m,c),h9,
                                          ren_groups_check(n,size,U,m,s,bij,root_v,tables,dec,gr)))
                                    case True{}:
                                      match b10:
                                        case False{}:
                                          +c: Candidate.Candidate<n,size> = encode(n,size,root_v,tables)
                                          Index.absurd({Checker.check_occ(n,size,m,c) == True{} : Bool},
                                            Correctness.false_absurd(Checker.check_declaration_disjoint(n,size,m,c),h10,
                                              ren_dd_check(n,size,U,m,s,bij,root_v,tables,dec,dd)))
                                        case True{}:
                                          +c: Candidate.Candidate<n,size> = encode(n,size,root_v,tables)
                                          +c1: Bool = Checker.check_typed(n,size,m,c)
                                          +c2: Bool = Checker.check_rooted(n,size,m,c)
                                          +c3: Bool = Checker.check_inherits(n,size,m,c)
                                          +c4: Bool = Checker.check_abstracts(n,size,m,c)
                                          +c5: Bool = Checker.check_parents(n,size,m,c)
                                          +c6: Bool = Checker.check_references(n,size,m,c)
                                          +c7: Bool = Checker.check_keys(n,size,m,c)
                                          +c8: Bool = Checker.check_multiplicities(n,size,m,c)
                                          +c9: Bool = Checker.check_groups(n,size,m,c)
                                          +c10: Bool = Checker.check_declaration_disjoint(n,size,m,c)
                                          +j9: {Bool.and(c9,c10) == True{} : Bool} = Lookup.and_join(c9,c10,h9,h10)
                                          +j8: {Bool.and(c8,Bool.and(c9,c10)) == True{} : Bool} =
                                            Lookup.and_join(c8,Bool.and(c9,c10),h8,j9)
                                          +j7: {Bool.and(c7,Bool.and(c8,Bool.and(c9,c10))) == True{} : Bool} =
                                            Lookup.and_join(c7,Bool.and(c8,Bool.and(c9,c10)),h7,j8)
                                          +j6: {Bool.and(c6,Bool.and(c7,Bool.and(c8,Bool.and(c9,c10)))) == True{} : Bool} =
                                            Lookup.and_join(c6,Bool.and(c7,Bool.and(c8,Bool.and(c9,c10))),h6,j7)
                                          +j5: {Bool.and(c5,Bool.and(c6,Bool.and(c7,Bool.and(c8,Bool.and(c9,c10))))) == True{} : Bool} =
                                            Lookup.and_join(c5,Bool.and(c6,Bool.and(c7,Bool.and(c8,Bool.and(c9,c10)))),h5,j6)
                                          +j4: {Bool.and(c4,Bool.and(c5,Bool.and(c6,Bool.and(c7,Bool.and(c8,Bool.and(c9,c10)))))) == True{} : Bool} =
                                            Lookup.and_join(c4,Bool.and(c5,Bool.and(c6,Bool.and(c7,Bool.and(c8,Bool.and(c9,c10))))),h4,j5)
                                          +j3: {Bool.and(c3,Bool.and(c4,Bool.and(c5,Bool.and(c6,Bool.and(c7,Bool.and(c8,Bool.and(c9,c10))))))) == True{} : Bool} =
                                            Lookup.and_join(c3,Bool.and(c4,Bool.and(c5,Bool.and(c6,Bool.and(c7,Bool.and(c8,Bool.and(c9,c10)))))),h3,j4)
                                          +j2: {Bool.and(c2,Bool.and(c3,Bool.and(c4,Bool.and(c5,Bool.and(c6,Bool.and(c7,Bool.and(c8,Bool.and(c9,c10)))))))) == True{} : Bool} =
                                            Lookup.and_join(c2,Bool.and(c3,Bool.and(c4,Bool.and(c5,Bool.and(c6,Bool.and(c7,Bool.and(c8,Bool.and(c9,c10))))))),h2,j3)
                                          Lookup.and_join(c1,Bool.and(c2,Bool.and(c3,Bool.and(c4,Bool.and(c5,Bool.and(c6,Bool.and(c7,Bool.and(c8,Bool.and(c9,c10)))))))),h1,j2)

def ren_sat_to_check(+n: Nat, +size: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +tables: DecidableTables<n,size>,
    dec: DecidableConfig<n,size,U,s,bij,root_v,tables>,
    sat_ren: Structural.StructuralSatisfies<n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v)>) ->
    {Checker.check_occ(n,size,m,encode(n,size,root_v,tables)) == True{} : Bool}:
  +c: Candidate.Candidate<n,size> = encode(n,size,root_v,tables)
  Structural.with_structural_satisfies(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),
    {Checker.check_occ(n,size,m,c) == True{} : Bool},sat_ren,
    ty => ro => inh => abs_c => pa => re => ke => mu => gr => dd =>
      ren_sat_to_check_go(n,size,U,m,s,bij,root_v,tables,
        Checker.check_typed(n,size,m,c),{==},
        Checker.check_rooted(n,size,m,c),{==},
        Checker.check_inherits(n,size,m,c),{==},
        Checker.check_abstracts(n,size,m,c),{==},
        Checker.check_parents(n,size,m,c),{==},
        Checker.check_references(n,size,m,c),{==},
        Checker.check_keys(n,size,m,c),{==},
        Checker.check_multiplicities(n,size,m,c),{==},
        Checker.check_groups(n,size,m,c),{==},
        Checker.check_declaration_disjoint(n,size,m,c),{==},
        dec,ty,ro,inh,abs_c,pa,re,ke,mu,gr,dd))

# [proof->req~clafer-structural-satisfaction~1]
def representable_of(+n: Nat, +size: Nat, -U: Data,
    +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>,
    +root_v: Index.At(size),
    +hroot: Structural.BijectionRel(U,Index.At(size),bij,Structural.config_root(n,U,s),root_v),
    +tables: DecidableTables<n,size>,
    bvs: Structural.Copies(18n,Structural.BijectionValid<U,Index.At(size),bij>),
    dec: DecidableConfig<n,size,U,s,bij,root_v,tables>,
    sat: Structural.StructuralSatisfies<n,U,m,s>) ->
    Structural.StructuralSatisfies<n,Index.At(size),m,
      Candidate.realize(n,size,encode(n,size,root_v,tables))>:
  Correctness.checks_sound(n,size,m,encode(n,size,root_v,tables),
    ren_sat_to_check(n,size,U,m,s,bij,root_v,tables,dec,
      Structural.structural_rename_forward(n,U,Index.At(size),m,s,bij,root_v,hroot,bvs,sat)))

# ============================================================================
# Section 4: representable_to (Realize Satisfaction -> Checker == True -> Renamed -> Orig)
# ============================================================================

def check_to_ren_opt_head_pair_use(+n: Nat, +size: Nat, -U: Data, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +d: Index.At(n), +x: Index.At(size), +k: Index.At(n), +y: Index.At(size),
    pair: Finite.Cell<
      Structural.InHead(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,x),
      Structural.InHead(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),k,y)>) ->
    (Structural.InHead(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,x) &
     (&k2: Index.At(n) ->
       ({Some{k} == Some{k2} : Maybe<&2,Index.At(n)>} &
        Structural.InHead(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),k2,y)))):
  match pair:
    case Finite.Cell{wdx,wky}: (wdx,(k,({==},wky)))

def check_to_ren_opt_head_pair(+n: Nat, +size: Nat, -U: Data, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +c: Candidate.Candidate<n,size>, +d: Index.At(n), +x: Index.At(size),
    +o: Maybe<&2,Index.At(n)>, +y: Index.At(size),
    +hdx: {Candidate.head_bit(n,size,c,d,x) == True{} : Bool},
    +ho: {Checker.opt_head_bit(n,size,c,o,y) == True{} : Bool},
    hto: BatchHeadTo(n,size,U,s,bij,root_v,c)) ->
    (Structural.InHead(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,x) &
     (&k: Index.At(n) ->
       ({o == Some{k} : Maybe<&2,Index.At(n)>} &
        Structural.InHead(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),k,y)))):
  match o:
    case None{}:
      Index.absurd(
        Structural.InHead(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,x) &
        (&k: Index.At(n) ->
          ({None{} == Some{k} : Maybe<&2,Index.At(n)>} &
           Structural.InHead(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),k,y))),
        Logic.false_true(ho))
    case Some{k}:
      check_to_ren_opt_head_pair_use(n,size,U,s,bij,root_v,d,x,k,y,
        batch_head_two(n,size,U,s,bij,root_v,c,hto,d,x,hdx,k,y,ho))

def check_to_ren_ctyped(+n: Nat, +size: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +tables: DecidableTables<n,size>,
    +hok: {Checker.all_q3_decl(n,size,m,encode(n,size,root_v,tables),Checker.Q3ContainsTyped{}) == True{} : Bool},
    dec: DecidableConfig<n,size,U,s,bij,root_v,tables>) ->
    Structural.ContainsTyped(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v)):
  match dec:
    case DecidableConfig{hto,hof,cto,cof,dto,dof}:
      +c: Candidate.Candidate<n,size> = encode(n,size,root_v,tables)
      d => p => x => mem => (
        +hd: {Checker.all_q1_obj(n,size,m,c,Checker.Q1ContainsTypedP{d}) == True{} : Bool} =
          Correctness.all_q3_decl_at(n,size,m,c,Checker.Q3ContainsTyped{},hok,d)
        +hp: {Checker.all_q0_obj(n,size,m,c,Checker.Q0ContainsTypedX{d,p}) == True{} : Bool} =
          Correctness.all_q1_obj_at(n,size,m,c,Checker.Q1ContainsTypedP{d},hd,p)
        +hand: {Bool.and(Candidate.head_bit(n,size,c,d,x),
            Checker.opt_head_bit(n,size,c,Core.row_parent(n,m,d),p)) == True{} : Bool} =
          DecideWF.imp_sound(Candidate.contains_bit(n,size,c,d,p,x),
            Bool.and(Candidate.head_bit(n,size,c,d,x),
              Checker.opt_head_bit(n,size,c,Core.row_parent(n,m,d),p)),
            Correctness.all_q0_obj_at(n,size,m,c,Checker.Q0ContainsTypedX{d,p},hp,x),
            cof(d,p,x,mem))
        check_to_ren_opt_head_pair(n,size,U,s,bij,root_v,c,d,x,Core.row_parent(n,m,d),p,
          Lookup.and_left(Candidate.head_bit(n,size,c,d,x),
            Checker.opt_head_bit(n,size,c,Core.row_parent(n,m,d),p),hand),
          Lookup.and_right(Candidate.head_bit(n,size,c,d,x),
            Checker.opt_head_bit(n,size,c,Core.row_parent(n,m,d),p),hand),
          hto)
      )

def check_to_ren_dtyped(+n: Nat, +size: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +tables: DecidableTables<n,size>,
    +hok: {Checker.all_q3_decl(n,size,m,encode(n,size,root_v,tables),Checker.Q3DerefTyped{}) == True{} : Bool},
    dec: DecidableConfig<n,size,U,s,bij,root_v,tables>) ->
    Structural.DerefTyped(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v)):
  match dec:
    case DecidableConfig{hto,hof,cto,cof,dto,dof}:
      +c: Candidate.Candidate<n,size> = encode(n,size,root_v,tables)
      d => x => t => mem => (
        +hd: {Checker.all_q1_obj(n,size,m,c,Checker.Q1DerefTypedX{d}) == True{} : Bool} =
          Correctness.all_q3_decl_at(n,size,m,c,Checker.Q3DerefTyped{},hok,d)
        +hx: {Checker.all_q0_obj(n,size,m,c,Checker.Q0DerefTypedT{d,x}) == True{} : Bool} =
          Correctness.all_q1_obj_at(n,size,m,c,Checker.Q1DerefTypedX{d},hd,x)
        +hand: {Bool.and(Candidate.head_bit(n,size,c,d,x),
            Checker.opt_head_bit(n,size,c,Core.row_target(n,m,d),t)) == True{} : Bool} =
          DecideWF.imp_sound(Candidate.deref_bit(n,size,c,d,x,t),
            Bool.and(Candidate.head_bit(n,size,c,d,x),
              Checker.opt_head_bit(n,size,c,Core.row_target(n,m,d),t)),
            Correctness.all_q0_obj_at(n,size,m,c,Checker.Q0DerefTypedT{d,x},hx,t),
            dof(d,x,t,mem))
        check_to_ren_opt_head_pair(n,size,U,s,bij,root_v,c,d,x,Core.row_target(n,m,d),t,
          Lookup.and_left(Candidate.head_bit(n,size,c,d,x),
            Checker.opt_head_bit(n,size,c,Core.row_target(n,m,d),t),hand),
          Lookup.and_right(Candidate.head_bit(n,size,c,d,x),
            Checker.opt_head_bit(n,size,c,Core.row_target(n,m,d),t),hand),
          hto)
      )

def check_to_ren_root_wit(+n: Nat, +size: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +c: Candidate.Candidate<n,size>, +x: Index.At(size),
    hto: BatchHeadTo(n,size,U,s,bij,root_v,c),
    wit: Correctness.Q0DeclWit<n,size,m,c,Checker.Q0NonRootHead{x}>) ->
    (&d: Index.At(n) ->
      (({d == Core.core_root(n,m) : Index.At(n)} -> Empty) &
       Structural.InHead(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,x))):
  match wit:
    case Correctness.Q0DeclWit{d,hd}:
      +d: Index.At(n) = d
      +hd: {Checker.eval_q0_decl(n,size,m,c,Checker.Q0NonRootHead{x},d) == True{} : Bool} = hd
      (d,
       (heq => Correctness.not_idx_eq_neq(n,d,Core.core_root(n,m),
          Lookup.and_left(Bool.not(Core.idx_eq(n,d,Core.core_root(n,m))),
            Candidate.head_bit(n,size,c,d,x),hd),heq),
        batch_head_one(n,size,U,s,bij,root_v,c,hto,d,x,
          Lookup.and_right(Bool.not(Core.idx_eq(n,d,Core.core_root(n,m))),
            Candidate.head_bit(n,size,c,d,x),hd))))

def check_to_ren_root_cover(+n: Nat, +size: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +c: Candidate.Candidate<n,size>, +x: Index.At(size),
    hto: BatchHeadTo(n,size,U,s,bij,root_v,c),
    sp: Either<&2,&2,{Core.idx_eq(size,x,root_v) == True{} : Bool},
      {Checker.any_q0_decl(n,size,m,c,Checker.Q0NonRootHead{x}) == True{} : Bool}>) ->
    Either<&1,&1,{x == root_v : Index.At(size)},
      &d: Index.At(n) ->
        (({d == Core.core_root(n,m) : Index.At(n)} -> Empty) &
         Structural.InHead(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,x))>:
  match sp:
    case Inl{heq}: Inl{Core.idx_eq_sound(size,x,root_v,heq)}
    case Inr{hany}:
      Inr{check_to_ren_root_wit(n,size,U,m,s,bij,root_v,c,x,hto,
        Correctness.any_q0_decl_witness(n,size,m,c,Checker.Q0NonRootHead{x},hany))}

def check_to_ren_rooted(+n: Nat, +size: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +tables: DecidableTables<n,size>,
    +hok: {Checker.check_rooted(n,size,m,encode(n,size,root_v,tables)) == True{} : Bool},
    dec1: DecidableConfig<n,size,U,s,bij,root_v,tables>,
    dec2: DecidableConfig<n,size,U,s,bij,root_v,tables>) ->
    Structural.Rooted(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v)):
  match dec1:
    case DecidableConfig{hto1,hof1,cto1,cof1,dto1,dof1}:
      match dec2:
        case DecidableConfig{hto2,hof2,cto2,cof2,dto2,dof2}:
          +c: Candidate.Candidate<n,size> = encode(n,size,root_v,tables)
          +p1: Bool = Candidate.head_bit(n,size,c,Core.core_root(n,m),root_v)
          +p2: Bool = Checker.all_q0_obj(n,size,m,c,Checker.Q0RootOnly{})
          +p3: Bool = Checker.all_q0_decl(n,size,m,c,Checker.Q0RootNotOther{})
          +p4: Bool = Checker.all_q1_obj(n,size,m,c,Checker.Q1RootCover{})
          +h12: {Bool.and(p1,p2) == True{} : Bool} = Lookup.and_left(Bool.and(p1,p2),Bool.and(p3,p4),hok)
          +h34: {Bool.and(p3,p4) == True{} : Bool} = Lookup.and_right(Bool.and(p1,p2),Bool.and(p3,p4),hok)
          +h1: {p1 == True{} : Bool} = Lookup.and_left(p1,p2,h12)
          +h2: {p2 == True{} : Bool} = Lookup.and_right(p1,p2,h12)
          +h3: {p3 == True{} : Bool} = Lookup.and_left(p3,p4,h34)
          +h4: {p4 == True{} : Bool} = Lookup.and_right(p3,p4,h34)
          ((batch_head_one(n,size,U,s,bij,root_v,c,hto1,Core.core_root(n,m),root_v,h1),
            x => hmem =>
              Core.idx_eq_sound(size,x,root_v,
                DecideWF.imp_sound(Candidate.head_bit(n,size,c,Core.core_root(n,m),x),
                  Core.idx_eq(size,x,root_v),
                  Correctness.all_q0_obj_at(n,size,m,c,Checker.Q0RootOnly{},h2,x),
                  hof1(Core.core_root(n,m),x,hmem)))),
           (d => hne => hmem =>
              Correctness.not_sound(Candidate.head_bit(n,size,c,d,root_v),
                DecideWF.imp_sound(Bool.not(Core.idx_eq(n,d,Core.core_root(n,m))),
                  Bool.not(Candidate.head_bit(n,size,c,d,root_v)),
                  Correctness.all_q0_decl_at(n,size,m,c,Checker.Q0RootNotOther{},h3,d),
                  Correctness.idx_neq_not_eq(n,d,Core.core_root(n,m),hne)),
                hof2(d,root_v,hmem)),
            x =>
              check_to_ren_root_cover(n,size,U,m,s,bij,root_v,c,x,hto2,
                Correctness.or_split(Core.idx_eq(size,x,root_v),
                  Checker.any_q0_decl(n,size,m,c,Checker.Q0NonRootHead{x}),
                  Correctness.all_q1_obj_at(n,size,m,c,Checker.Q1RootCover{},h4,x)))))

def check_to_ren_inherits(+n: Nat, +size: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +tables: DecidableTables<n,size>,
    +hok: {Checker.check_inherits(n,size,m,encode(n,size,root_v,tables)) == True{} : Bool},
    dec: DecidableConfig<n,size,U,s,bij,root_v,tables>) ->
    Structural.Inherits(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v)):
  match dec:
    case DecidableConfig{hto,hof,cto,cof,dto,dof}:
      +c: Candidate.Candidate<n,size> = encode(n,size,root_v,tables)
      d => sup => hsup => x => hdx => (
        +hd: {Checker.inherits_opt(n,size,m,c,d,Core.row_super(n,m,d)) == True{} : Bool} =
          Correctness.all_q3_decl_at(n,size,m,c,Checker.Q3Inherits{},hok,d)
        +hopt: {Checker.all_q0_obj(n,size,m,c,Checker.Q0Inherits{d,sup}) == True{} : Bool} =
          Equal.trans(Bool,
            Checker.all_q0_obj(n,size,m,c,Checker.Q0Inherits{d,sup}),
            Checker.inherits_opt(n,size,m,c,d,Core.row_super(n,m,d)),True{},
            Equal.cong(Maybe<&2,Index.At(n)>,Bool,o => Checker.inherits_opt(n,size,m,c,d,o),
              Some{sup},Core.row_super(n,m,d),
              Equal.sym(Maybe<&2,Index.At(n)>,Core.row_super(n,m,d),Some{sup},hsup)),
            hd)
        batch_head_one(n,size,U,s,bij,root_v,c,hto,sup,x,
          DecideWF.imp_sound(Candidate.head_bit(n,size,c,d,x),Candidate.head_bit(n,size,c,sup,x),
            Correctness.all_q0_obj_at(n,size,m,c,Checker.Q0Inherits{d,sup},hopt,x),
            hof(d,x,hdx)))
      )

def check_to_ren_abs_wit(+n: Nat, +size: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +c: Candidate.Candidate<n,size>, +d: Index.At(n), +x: Index.At(size),
    hto: BatchHeadTo(n,size,U,s,bij,root_v,c),
    wit: Correctness.Q0DeclWit<n,size,m,c,Checker.Q0AbstractSub{d,x}>) ->
    (&e: Index.At(n) ->
      ({Core.row_super(n,m,e) == Some{d} : Maybe<&2,Index.At(n)>} &
       Structural.InHead(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),e,x))):
  match wit:
    case Correctness.Q0DeclWit{e,he}:
      +e: Index.At(n) = e
      +he: {Checker.eval_q0_decl(n,size,m,c,Checker.Q0AbstractSub{d,x},e) == True{} : Bool} = he
      (e,
       (Core.opt_idx_eq_sound(n,Core.row_super(n,m,e),Some{d},
          Lookup.and_left(Core.opt_idx_eq(n,Core.row_super(n,m,e),Some{d}),
            Candidate.head_bit(n,size,c,e,x),he)),
        batch_head_one(n,size,U,s,bij,root_v,c,hto,e,x,
          Lookup.and_right(Core.opt_idx_eq(n,Core.row_super(n,m,e),Some{d}),
            Candidate.head_bit(n,size,c,e,x),he))))

def check_to_ren_two_head_bits(+n: Nat, +size: Nat, -U: Data, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +c: Candidate.Candidate<n,size>, +e1: Index.At(n), +e2: Index.At(n), +x: Index.At(size),
    +b1: Bool, hb1: {Candidate.head_bit(n,size,c,e1,x) == b1 : Bool},
    h1: Structural.InHead(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),e1,x),
    h2: Structural.InHead(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),e2,x),
    hof: HeadOf(n,size,U,s,bij,root_v,c)) ->
    {Bool.and(Candidate.head_bit(n,size,c,e1,x),Candidate.head_bit(n,size,c,e2,x)) == True{} : Bool}:
  match b1:
    case False{}:
      Index.absurd(
        {Bool.and(Candidate.head_bit(n,size,c,e1,x),Candidate.head_bit(n,size,c,e2,x)) == True{} : Bool},
        Correctness.false_absurd(Candidate.head_bit(n,size,c,e1,x),hb1,hof(e1,x,h1)))
    case True{}:
      Lookup.and_join(Candidate.head_bit(n,size,c,e1,x),Candidate.head_bit(n,size,c,e2,x),
        hb1,hof(e2,x,h2))

def check_to_ren_abstracts(+n: Nat, +size: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +tables: DecidableTables<n,size>,
    +hok: {Checker.check_abstracts(n,size,m,encode(n,size,root_v,tables)) == True{} : Bool},
    dec1: DecidableConfig<n,size,U,s,bij,root_v,tables>,
    dec2: DecidableConfig<n,size,U,s,bij,root_v,tables>) ->
    Structural.Abstracts(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v)):
  match dec1:
    case DecidableConfig{hto1,hof1,cto1,cof1,dto1,dof1}:
      match dec2:
        case DecidableConfig{hto2,hof2,cto2,cof2,dto2,dof2}:
          +c: Candidate.Candidate<n,size> = encode(n,size,root_v,tables)
          d => habs => (
            +hd: {Checker.abstracts_flag(n,size,m,c,d,Core.row_abstract(n,m,d)) == True{} : Bool} =
              Correctness.all_q3_decl_at(n,size,m,c,Checker.Q3Abstracts{},hok,d)
            +hpair: {Bool.and(Checker.all_q1_obj(n,size,m,c,Checker.Q1AbstractCover{d}),
                Checker.all_q2_decl(n,size,m,c,Checker.Q2AbstractDisjE1{d})) == True{} : Bool} =
              Equal.trans(Bool,
                Bool.and(Checker.all_q1_obj(n,size,m,c,Checker.Q1AbstractCover{d}),
                  Checker.all_q2_decl(n,size,m,c,Checker.Q2AbstractDisjE1{d})),
                Checker.abstracts_flag(n,size,m,c,d,Core.row_abstract(n,m,d)),True{},
                Equal.cong(Bool,Bool,b => Checker.abstracts_flag(n,size,m,c,d,b),
                  True{},Core.row_abstract(n,m,d),
                  Equal.sym(Bool,Core.row_abstract(n,m,d),True{},habs)),hd)
            +hcov: {Checker.all_q1_obj(n,size,m,c,Checker.Q1AbstractCover{d}) == True{} : Bool} =
              Lookup.and_left(Checker.all_q1_obj(n,size,m,c,Checker.Q1AbstractCover{d}),
                Checker.all_q2_decl(n,size,m,c,Checker.Q2AbstractDisjE1{d}),hpair)
            +hdisj: {Checker.all_q2_decl(n,size,m,c,Checker.Q2AbstractDisjE1{d}) == True{} : Bool} =
              Lookup.and_right(Checker.all_q1_obj(n,size,m,c,Checker.Q1AbstractCover{d}),
                Checker.all_q2_decl(n,size,m,c,Checker.Q2AbstractDisjE1{d}),hpair)
            (x => hdx =>
               check_to_ren_abs_wit(n,size,U,m,s,bij,root_v,c,d,x,hto1,
                 Correctness.any_q0_decl_witness(n,size,m,c,Checker.Q0AbstractSub{d,x},
                   DecideWF.imp_sound(Candidate.head_bit(n,size,c,d,x),
                     Checker.any_q0_decl(n,size,m,c,Checker.Q0AbstractSub{d,x}),
                     Correctness.all_q1_obj_at(n,size,m,c,Checker.Q1AbstractCover{d},hcov,x),
                     hof1(d,x,hdx)))),
             e1 => e2 => he1 => he2 => hne => x => hx1 => hx2 => (
               +hq1: {Checker.all_q1_decl(n,size,m,c,Checker.Q1AbstractDisjE2{d,e1}) == True{} : Bool} =
                 DecideWF.imp_sound(Core.opt_idx_eq(n,Core.row_super(n,m,e1),Some{d}),
                   Checker.all_q1_decl(n,size,m,c,Checker.Q1AbstractDisjE2{d,e1}),
                   Correctness.all_q2_decl_at(n,size,m,c,Checker.Q2AbstractDisjE1{d},hdisj,e1),
                   Core.opt_idx_eq_complete(n,Core.row_super(n,m,e1),Some{d},he1))
               +hq0: {Checker.all_q0_obj(n,size,m,c,Checker.Q0DisjPair{e1,e2}) == True{} : Bool} =
                 DecideWF.imp_sound(
                   Bool.and(Core.opt_idx_eq(n,Core.row_super(n,m,e2),Some{d}),Bool.not(Core.idx_eq(n,e1,e2))),
                   Checker.all_q0_obj(n,size,m,c,Checker.Q0DisjPair{e1,e2}),
                   Correctness.all_q1_decl_at(n,size,m,c,Checker.Q1AbstractDisjE2{d,e1},hq1,e2),
                   Lookup.and_join(Core.opt_idx_eq(n,Core.row_super(n,m,e2),Some{d}),Bool.not(Core.idx_eq(n,e1,e2)),
                     Core.opt_idx_eq_complete(n,Core.row_super(n,m,e2),Some{d},he2),
                     Correctness.idx_neq_not_eq(n,e1,e2,hne)))
               Correctness.not_sound(
                 Bool.and(Candidate.head_bit(n,size,c,e1,x),Candidate.head_bit(n,size,c,e2,x)),
                 Correctness.all_q0_obj_at(n,size,m,c,Checker.Q0DisjPair{e1,e2},hq0,x),
                 check_to_ren_two_head_bits(n,size,U,s,bij,root_v,c,e1,e2,x,
                   Candidate.head_bit(n,size,c,e1,x),{==},hx1,hx2,hof2))
             ))
          )

def check_to_ren_two_contains(+n: Nat, +size: Nat, -U: Data, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +c: Candidate.Candidate<n,size>, +d: Index.At(n),
    +p1: Index.At(size), +x1: Index.At(size), +p2: Index.At(size), +x2: Index.At(size),
    +b1: Bool, hb1: {Candidate.contains_bit(n,size,c,d,p1,x1) == b1 : Bool},
    h1: Structural.InContains(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p1,x1),
    h2: Structural.InContains(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p2,x2),
    cof: ContainsOf(n,size,U,s,bij,root_v,c)) ->
    Finite.Cell<{Candidate.contains_bit(n,size,c,d,p1,x1) == True{} : Bool},
      {Candidate.contains_bit(n,size,c,d,p2,x2) == True{} : Bool}>:
  match b1:
    case False{}:
      Index.absurd(
        Finite.Cell<{Candidate.contains_bit(n,size,c,d,p1,x1) == True{} : Bool},
          {Candidate.contains_bit(n,size,c,d,p2,x2) == True{} : Bool}>,
        Correctness.false_absurd(Candidate.contains_bit(n,size,c,d,p1,x1),hb1,cof(d,p1,x1,h1)))
    case True{}:
      Finite.Cell{hb1,cof(d,p2,x2,h2)}

def check_to_ren_par_uniq_use(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), +x: Index.At(size), +p1: Index.At(size), +p2: Index.At(size),
    +huniq: {Checker.all_q1_obj(n,size,m,c,Checker.Q1UniqueParent1{d,x}) == True{} : Bool},
    bits: Finite.Cell<{Candidate.contains_bit(n,size,c,d,p1,x) == True{} : Bool},
      {Candidate.contains_bit(n,size,c,d,p2,x) == True{} : Bool}>) -> {p1 == p2 : Index.At(size)}:
  match bits:
    case Finite.Cell{hp1,hp2}:
      +hq0: {Checker.all_q0_obj(n,size,m,c,Checker.Q0UniqueParent2{d,x,p1}) == True{} : Bool} =
        DecideWF.imp_sound(Candidate.contains_bit(n,size,c,d,p1,x),
          Checker.all_q0_obj(n,size,m,c,Checker.Q0UniqueParent2{d,x,p1}),
          Correctness.all_q1_obj_at(n,size,m,c,Checker.Q1UniqueParent1{d,x},huniq,p1),hp1)
      Core.idx_eq_sound(size,p1,p2,
        DecideWF.imp_sound(Candidate.contains_bit(n,size,c,d,p2,x),
          Core.idx_eq(size,p1,p2),
          Correctness.all_q0_obj_at(n,size,m,c,Checker.Q0UniqueParent2{d,x,p1},hq0,p2),hp2))

def check_to_ren_par_wit(+n: Nat, +size: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +c: Candidate.Candidate<n,size>, +d: Index.At(n), +x: Index.At(size),
    cto: BatchContainsTo(n,size,U,s,bij,root_v,c),
    cof: ContainsOf(n,size,U,s,bij,root_v,c),
    wit: Correctness.Q0ObjWit<n,size,m,c,Checker.Q0HasParent{d,x}>,
    +huniq: {Checker.all_q1_obj(n,size,m,c,Checker.Q1UniqueParent1{d,x}) == True{} : Bool}) ->
    Structural.UniqueParent(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,x):
  match wit:
    case Correctness.Q0ObjWit{p,hp}:
      +p: Index.At(size) = p
      (p,
       (batch_contains_one(n,size,U,s,bij,root_v,c,cto,d,p,x,hp),
        p1 => p2 => h1 => h2 =>
          check_to_ren_par_uniq_use(n,size,m,c,d,x,p1,p2,huniq,
            check_to_ren_two_contains(n,size,U,s,bij,root_v,c,d,p1,x,p2,x,
              Candidate.contains_bit(n,size,c,d,p1,x),{==},h1,h2,cof))))

def check_to_ren_parents(+n: Nat, +size: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +tables: DecidableTables<n,size>,
    +hok: {Checker.check_parents(n,size,m,encode(n,size,root_v,tables)) == True{} : Bool},
    dec: DecidableConfig<n,size,U,s,bij,root_v,tables>) ->
    Structural.Parents(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v)):
  match dec:
    case DecidableConfig{hto,hof,cto,cof,dto,dof}:
      +c: Candidate.Candidate<n,size> = encode(n,size,root_v,tables)
      d => par_d => hpar => x => hdx => (
        +hd: {Checker.parents_opt(n,size,m,c,d,Core.row_parent(n,m,d)) == True{} : Bool} =
          Correctness.all_q3_decl_at(n,size,m,c,Checker.Q3Parents{},hok,d)
        +hq2: {Checker.all_q2_obj(n,size,m,c,Checker.Q2ParentsX{d}) == True{} : Bool} =
          Equal.trans(Bool,
            Checker.all_q2_obj(n,size,m,c,Checker.Q2ParentsX{d}),
            Checker.parents_opt(n,size,m,c,d,Core.row_parent(n,m,d)),True{},
            Equal.cong(Maybe<&2,Index.At(n)>,Bool,o => Checker.parents_opt(n,size,m,c,d,o),
              Some{par_d},Core.row_parent(n,m,d),
              Equal.sym(Maybe<&2,Index.At(n)>,Core.row_parent(n,m,d),Some{par_d},hpar)),hd)
        +hand: {Bool.and(Checker.any_q0_obj(n,size,m,c,Checker.Q0HasParent{d,x}),
            Checker.all_q1_obj(n,size,m,c,Checker.Q1UniqueParent1{d,x})) == True{} : Bool} =
          DecideWF.imp_sound(Candidate.head_bit(n,size,c,d,x),
            Bool.and(Checker.any_q0_obj(n,size,m,c,Checker.Q0HasParent{d,x}),
              Checker.all_q1_obj(n,size,m,c,Checker.Q1UniqueParent1{d,x})),
            Correctness.all_q2_obj_at(n,size,m,c,Checker.Q2ParentsX{d},hq2,x),
            hof(d,x,hdx))
        check_to_ren_par_wit(n,size,U,m,s,bij,root_v,c,d,x,cto,cof,
          Correctness.any_q0_obj_witness(n,size,m,c,Checker.Q0HasParent{d,x},
            Lookup.and_left(Checker.any_q0_obj(n,size,m,c,Checker.Q0HasParent{d,x}),
              Checker.all_q1_obj(n,size,m,c,Checker.Q1UniqueParent1{d,x}),hand)),
          Lookup.and_right(Checker.any_q0_obj(n,size,m,c,Checker.Q0HasParent{d,x}),
            Checker.all_q1_obj(n,size,m,c,Checker.Q1UniqueParent1{d,x}),hand))
      )

def check_to_ren_two_deref(+n: Nat, +size: Nat, -U: Data, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +c: Candidate.Candidate<n,size>, +d: Index.At(n),
    +x1: Index.At(size), +t1: Index.At(size), +x2: Index.At(size), +t2: Index.At(size),
    +b1: Bool, hb1: {Candidate.deref_bit(n,size,c,d,x1,t1) == b1 : Bool},
    h1: Structural.InDeref(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,x1,t1),
    h2: Structural.InDeref(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,x2,t2),
    dof: DerefOf(n,size,U,s,bij,root_v,c)) ->
    Finite.Cell<{Candidate.deref_bit(n,size,c,d,x1,t1) == True{} : Bool},
      {Candidate.deref_bit(n,size,c,d,x2,t2) == True{} : Bool}>:
  match b1:
    case False{}:
      Index.absurd(
        Finite.Cell<{Candidate.deref_bit(n,size,c,d,x1,t1) == True{} : Bool},
          {Candidate.deref_bit(n,size,c,d,x2,t2) == True{} : Bool}>,
        Correctness.false_absurd(Candidate.deref_bit(n,size,c,d,x1,t1),hb1,dof(d,x1,t1,h1)))
    case True{}:
      Finite.Cell{hb1,dof(d,x2,t2,h2)}

def check_to_ren_ref_uniq_use(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), +x: Index.At(size), +t1: Index.At(size), +t2: Index.At(size),
    +huniq: {Checker.all_q1_obj(n,size,m,c,Checker.Q1UniqueDeref1{d,x}) == True{} : Bool},
    bits: Finite.Cell<{Candidate.deref_bit(n,size,c,d,x,t1) == True{} : Bool},
      {Candidate.deref_bit(n,size,c,d,x,t2) == True{} : Bool}>) -> {t1 == t2 : Index.At(size)}:
  match bits:
    case Finite.Cell{ht1,ht2}:
      +hq0: {Checker.all_q0_obj(n,size,m,c,Checker.Q0UniqueDeref2{d,x,t1}) == True{} : Bool} =
        DecideWF.imp_sound(Candidate.deref_bit(n,size,c,d,x,t1),
          Checker.all_q0_obj(n,size,m,c,Checker.Q0UniqueDeref2{d,x,t1}),
          Correctness.all_q1_obj_at(n,size,m,c,Checker.Q1UniqueDeref1{d,x},huniq,t1),ht1)
      Core.idx_eq_sound(size,t1,t2,
        DecideWF.imp_sound(Candidate.deref_bit(n,size,c,d,x,t2),
          Core.idx_eq(size,t1,t2),
          Correctness.all_q0_obj_at(n,size,m,c,Checker.Q0UniqueDeref2{d,x,t1},hq0,t2),ht2))

def check_to_ren_ref_wit(+n: Nat, +size: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +c: Candidate.Candidate<n,size>, +d: Index.At(n), +x: Index.At(size),
    dto: BatchDerefTo(n,size,U,s,bij,root_v,c),
    dof: DerefOf(n,size,U,s,bij,root_v,c),
    wit: Correctness.Q0ObjWit<n,size,m,c,Checker.Q0HasDeref{d,x}>,
    +huniq: {Checker.all_q1_obj(n,size,m,c,Checker.Q1UniqueDeref1{d,x}) == True{} : Bool}) ->
    Structural.UniqueDeref(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,x):
  match wit:
    case Correctness.Q0ObjWit{t,ht}:
      +t: Index.At(size) = t
      (t,
       (batch_deref_one(n,size,U,s,bij,root_v,c,dto,d,x,t,ht),
        t1 => t2 => h1 => h2 =>
          check_to_ren_ref_uniq_use(n,size,m,c,d,x,t1,t2,huniq,
            check_to_ren_two_deref(n,size,U,s,bij,root_v,c,d,x,t1,x,t2,
              Candidate.deref_bit(n,size,c,d,x,t1),{==},h1,h2,dof))))

def check_to_ren_references(+n: Nat, +size: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +tables: DecidableTables<n,size>,
    +hok: {Checker.check_references(n,size,m,encode(n,size,root_v,tables)) == True{} : Bool},
    dec: DecidableConfig<n,size,U,s,bij,root_v,tables>) ->
    Structural.References(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v)):
  match dec:
    case DecidableConfig{hto,hof,cto,cof,dto,dof}:
      +c: Candidate.Candidate<n,size> = encode(n,size,root_v,tables)
      d => tgt_d => htgt => x => hdx => (
        +hd: {Checker.references_opt(n,size,m,c,d,Core.row_target(n,m,d)) == True{} : Bool} =
          Correctness.all_q3_decl_at(n,size,m,c,Checker.Q3References{},hok,d)
        +hq2: {Checker.all_q2_obj(n,size,m,c,Checker.Q2ReferencesX{d}) == True{} : Bool} =
          Equal.trans(Bool,
            Checker.all_q2_obj(n,size,m,c,Checker.Q2ReferencesX{d}),
            Checker.references_opt(n,size,m,c,d,Core.row_target(n,m,d)),True{},
            Equal.cong(Maybe<&2,Index.At(n)>,Bool,o => Checker.references_opt(n,size,m,c,d,o),
              Some{tgt_d},Core.row_target(n,m,d),
              Equal.sym(Maybe<&2,Index.At(n)>,Core.row_target(n,m,d),Some{tgt_d},htgt)),hd)
        +hand: {Bool.and(Checker.any_q0_obj(n,size,m,c,Checker.Q0HasDeref{d,x}),
            Checker.all_q1_obj(n,size,m,c,Checker.Q1UniqueDeref1{d,x})) == True{} : Bool} =
          DecideWF.imp_sound(Candidate.head_bit(n,size,c,d,x),
            Bool.and(Checker.any_q0_obj(n,size,m,c,Checker.Q0HasDeref{d,x}),
              Checker.all_q1_obj(n,size,m,c,Checker.Q1UniqueDeref1{d,x})),
            Correctness.all_q2_obj_at(n,size,m,c,Checker.Q2ReferencesX{d},hq2,x),
            hof(d,x,hdx))
        check_to_ren_ref_wit(n,size,U,m,s,bij,root_v,c,d,x,dto,dof,
          Correctness.any_q0_obj_witness(n,size,m,c,Checker.Q0HasDeref{d,x},
            Lookup.and_left(Checker.any_q0_obj(n,size,m,c,Checker.Q0HasDeref{d,x}),
              Checker.all_q1_obj(n,size,m,c,Checker.Q1UniqueDeref1{d,x}),hand)),
          Lookup.and_right(Checker.any_q0_obj(n,size,m,c,Checker.Q0HasDeref{d,x}),
            Checker.all_q1_obj(n,size,m,c,Checker.Q1UniqueDeref1{d,x}),hand))
      )

def check_to_ren_keys_refute_par_use(+n: Nat, +size: Nat, +m: Core.Core<n>,
    +c: Candidate.Candidate<n,size>, +d: Index.At(n), +p: Index.At(size), +x: Index.At(size), +y: Index.At(size),
    hf: {Checker.any_q0_obj(n,size,m,c,Checker.Q0SameParent{d,x,y}) == False{} : Bool},
    bits: Finite.Cell<{Candidate.contains_bit(n,size,c,d,p,x) == True{} : Bool},
      {Candidate.contains_bit(n,size,c,d,p,y) == True{} : Bool}>) -> Empty:
  match bits:
    case Finite.Cell{bpx,bpy}:
      Correctness.any_q0_obj_false_at(n,size,m,c,Checker.Q0SameParent{d,x,y},hf,p,
        Lookup.and_join(Candidate.contains_bit(n,size,c,d,p,x),
          Candidate.contains_bit(n,size,c,d,p,y),bpx,bpy))

def check_to_ren_keys_refute_par(+n: Nat, +size: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +c: Candidate.Candidate<n,size>, +d: Index.At(n), +x: Index.At(size), +y: Index.At(size),
    hf: {Checker.any_q0_obj(n,size,m,c,Checker.Q0SameParent{d,x,y}) == False{} : Bool},
    cof: ContainsOf(n,size,U,s,bij,root_v,c),
    sp: Structural.SameParent<n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,x,y>) -> Empty:
  match sp:
    case Structural.SameParent{p,hpx,hpy}:
      check_to_ren_keys_refute_par_use(n,size,m,c,d,p,x,y,hf,
        check_to_ren_two_contains(n,size,U,s,bij,root_v,c,d,p,x,p,y,
          Candidate.contains_bit(n,size,c,d,p,x),{==},hpx,hpy,cof))

def check_to_ren_keys_refute_der_use(+n: Nat, +size: Nat, +m: Core.Core<n>,
    +c: Candidate.Candidate<n,size>, +d: Index.At(n), +t: Index.At(size), +x: Index.At(size), +y: Index.At(size),
    hf: {Checker.any_q0_obj(n,size,m,c,Checker.Q0SameDeref{d,x,y}) == False{} : Bool},
    bits: Finite.Cell<{Candidate.deref_bit(n,size,c,d,x,t) == True{} : Bool},
      {Candidate.deref_bit(n,size,c,d,y,t) == True{} : Bool}>) -> Empty:
  match bits:
    case Finite.Cell{bxt,byt}:
      Correctness.any_q0_obj_false_at(n,size,m,c,Checker.Q0SameDeref{d,x,y},hf,t,
        Lookup.and_join(Candidate.deref_bit(n,size,c,d,x,t),
          Candidate.deref_bit(n,size,c,d,y,t),bxt,byt))

def check_to_ren_keys_refute_der(+n: Nat, +size: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +c: Candidate.Candidate<n,size>, +d: Index.At(n), +x: Index.At(size), +y: Index.At(size),
    hf: {Checker.any_q0_obj(n,size,m,c,Checker.Q0SameDeref{d,x,y}) == False{} : Bool},
    dof: DerefOf(n,size,U,s,bij,root_v,c),
    sd: Structural.SameDeref<n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,x,y>) -> Empty:
  match sd:
    case Structural.SameDeref{t,hxt,hyt}:
      check_to_ren_keys_refute_der_use(n,size,m,c,d,t,x,y,hf,
        check_to_ren_two_deref(n,size,U,s,bij,root_v,c,d,x,t,y,t,
          Candidate.deref_bit(n,size,c,d,x,t),{==},hxt,hyt,dof))

def check_to_ren_keys_sel(+n: Nat, +size: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +c: Candidate.Candidate<n,size>, +d: Index.At(n), +x: Index.At(size), +y: Index.At(size),
    +b_par: Bool, hb_par: {Checker.any_q0_obj(n,size,m,c,Checker.Q0SameParent{d,x,y}) == b_par : Bool},
    +b_der: Bool, hb_der: {Checker.any_q0_obj(n,size,m,c,Checker.Q0SameDeref{d,x,y}) == b_der : Bool},
    hdy: {Candidate.head_bit(n,size,c,d,y) == True{} : Bool},
    himp: {Checker.eval_q1_obj(n,size,m,c,Checker.Q1KeyY{d,x},y) == True{} : Bool},
    cof: ContainsOf(n,size,U,s,bij,root_v,c),
    dof: DerefOf(n,size,U,s,bij,root_v,c),
    sel: Choice.Select(
      Structural.SameParent<n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,x,y>,
      Structural.SameDeref<n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,x,y>)) ->
    {x == y : Index.At(size)}:
  match b_par:
    case False{}:
      Index.absurd({x == y : Index.At(size)},
        check_to_ren_keys_refute_par(n,size,U,m,s,bij,root_v,c,d,x,y,hb_par,cof,sel(Index.ZeroIndex{})))
    case True{}:
      match b_der:
        case False{}:
          Index.absurd({x == y : Index.At(size)},
            check_to_ren_keys_refute_der(n,size,U,m,s,bij,root_v,c,d,x,y,hb_der,dof,
              sel(Index.NextIndex{Index.ZeroIndex{}})))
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

def check_to_ren_keys_ant(+n: Nat, +size: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +c: Candidate.Candidate<n,size>, +d: Index.At(n), +x: Index.At(size), +y: Index.At(size),
    +hq2: {Checker.all_q2_obj(n,size,m,c,Checker.Q2KeyX{d}) == True{} : Bool},
    +bx: Bool, hbx: {Candidate.head_bit(n,size,c,d,x) == bx : Bool},
    hof: HeadOf(n,size,U,s,bij,root_v,c),
    cof: ContainsOf(n,size,U,s,bij,root_v,c),
    dof: DerefOf(n,size,U,s,bij,root_v,c),
    ant: Structural.KeyAntecedent(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,x,y)) ->
    {x == y : Index.At(size)}:
  match bx:
    case False{}:
      match ant:
        case (hmx,(hmy,sel)):
          Index.absurd({x == y : Index.At(size)},
            Correctness.false_absurd(Candidate.head_bit(n,size,c,d,x),hbx,hof(d,x,hmx)))
    case True{}:
      match ant:
        case (hmx,(hmy,sel)):
          +hq1: {Checker.all_q1_obj(n,size,m,c,Checker.Q1KeyY{d,x}) == True{} : Bool} =
            DecideWF.imp_sound(Candidate.head_bit(n,size,c,d,x),
              Checker.all_q1_obj(n,size,m,c,Checker.Q1KeyY{d,x}),
              Correctness.all_q2_obj_at(n,size,m,c,Checker.Q2KeyX{d},hq2,x),hbx)
          check_to_ren_keys_sel(n,size,U,m,s,bij,root_v,c,d,x,y,
            Checker.any_q0_obj(n,size,m,c,Checker.Q0SameParent{d,x,y}),{==},
            Checker.any_q0_obj(n,size,m,c,Checker.Q0SameDeref{d,x,y}),{==},
            hof(d,y,hmy),
            Correctness.all_q1_obj_at(n,size,m,c,Checker.Q1KeyY{d,x},hq1,y),
            cof,dof,sel)

def check_to_ren_keys(+n: Nat, +size: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +tables: DecidableTables<n,size>,
    +hok: {Checker.check_keys(n,size,m,encode(n,size,root_v,tables)) == True{} : Bool},
    dec: DecidableConfig<n,size,U,s,bij,root_v,tables>) ->
    Structural.Keys(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v)):
  match dec:
    case DecidableConfig{hto,hof,cto,cof,dto,dof}:
      +c: Candidate.Candidate<n,size> = encode(n,size,root_v,tables)
      d => hk => x => y => ant =>
        check_to_ren_keys_ant(n,size,U,m,s,bij,root_v,c,d,x,y,
          Correctness.keys_ref_to_q2(n,size,m,c,d,Core.row_ref(n,m,d),hk,
            Correctness.all_q3_decl_at(n,size,m,c,Checker.Q3Keys{},hok,d)),
          Candidate.head_bit(n,size,c,d,x),{==},hof,cof,dof,ant)

def count_upper_to_range(-H: Data, -I: Data, +key: Fn.Code<H,I>, +k: Nat, +hi: Builtin.Upper,
    emb_to_idx: Embedding.Embedding<H,Index.At(k),I,Index.At(k),key,Fn.identity(Index.At(k))>,
    +hhi_b: {Count.count_upper_bool(k,hi) == True{} : Bool}) ->
    Range.Upper(H,I,key,hi):
  match hi:
    case Builtin.Unbounded{}: Unit{}
    case Builtin.Finite{u}:
      Embedding.trans(H,Index.At(k),Index.At(u),I,Index.At(k),Index.At(u),
        key,Fn.identity(Index.At(k)),Fn.identity(Index.At(u)),
        emb_to_idx,FiniteEmbedding.of_le(k,u,DecideWF.le_of_bool(k,u,hhi_b)))

def count_bool_to_range_in(-H: Data, -I: Data, +key: Fn.Code<H,I>, +k: Nat, +r: Builtin.Range,
    emb_of_idx: Embedding.Embedding<Index.At(k),H,Index.At(k),I,Fn.identity(Index.At(k)),key>,
    emb_to_idx: Embedding.Embedding<H,Index.At(k),I,Index.At(k),key,Fn.identity(Index.At(k))>,
    +hcr: {Count.count_in_range_bool(r,k) == True{} : Bool}) ->
    Range.InRange(H,I,key,r):
  match r:
    case Builtin.Range{lo,hi}:
      +hle_lo: Order.LE(lo,k) =
        DecideWF.le_of_bool(lo,k,Lookup.and_left(DecideWF.is_le_nat(lo,k),Count.count_upper_bool(k,hi),hcr))
      +hhi_b: {Count.count_upper_bool(k,hi) == True{} : Bool} =
        Lookup.and_right(DecideWF.is_le_nat(lo,k),Count.count_upper_bool(k,hi),hcr)
      (Embedding.trans(Index.At(lo),Index.At(k),H,Index.At(lo),Index.At(k),I,
         Fn.identity(Index.At(lo)),Fn.identity(Index.At(k)),key,
         FiniteEmbedding.of_le(lo,k,hle_lo),emb_of_idx),
       count_upper_to_range(H,I,key,k,hi,emb_to_idx,hhi_b))

def check_to_ren_multiplicities(+n: Nat, +size: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +tables: DecidableTables<n,size>,
    +hok: {Checker.check_multiplicities(n,size,m,encode(n,size,root_v,tables)) == True{} : Bool},
    dec: DecidableConfig<n,size,U,s,bij,root_v,tables>) ->
    Structural.Multiplicities(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v)):
  match dec:
    case DecidableConfig{hto,hof,cto,cof,dto,dof}:
      +c: Candidate.Candidate<n,size> = encode(n,size,root_v,tables)
      d => par_d => hpar => p => hp_mem => (
        +hd: {Checker.mult_opt(n,size,m,c,d,Core.row_parent(n,m,d)) == True{} : Bool} =
          Correctness.all_q3_decl_at(n,size,m,c,Checker.Q3Multiplicities{},hok,d)
        +hq0: {Checker.all_q0_obj(n,size,m,c,Checker.Q0Mult{d,par_d}) == True{} : Bool} =
          Equal.trans(Bool,
            Checker.all_q0_obj(n,size,m,c,Checker.Q0Mult{d,par_d}),
            Checker.mult_opt(n,size,m,c,d,Core.row_parent(n,m,d)),True{},
            Equal.cong(Maybe<&2,Index.At(n)>,Bool,o => Checker.mult_opt(n,size,m,c,d,o),
              Some{par_d},Core.row_parent(n,m,d),
              Equal.sym(Maybe<&2,Index.At(n)>,Core.row_parent(n,m,d),Some{par_d},hpar)),hd)
        +hcr: {Count.count_in_range_bool(Core.row_mult(n,m,d),Count.contains_count(n,size,c,d,p)) == True{} : Bool} =
          DecideWF.imp_sound(Candidate.head_bit(n,size,c,par_d,p),
            Count.count_in_range_bool(Core.row_mult(n,m,d),Count.contains_count(n,size,c,d,p)),
            Correctness.all_q0_obj_at(n,size,m,c,Checker.Q0Mult{d,par_d},hq0,p),
            hof(par_d,p,hp_mem))
        count_bool_to_range_in(
          Structural.ContainsFiber<n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>,
          Index.At(size),
          Structural.contains_fiber_key(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p),
          Count.contains_count(n,size,c,d,p),Core.row_mult(n,m,d),
          idx_to_cf_emb(n,size,U,s,bij,root_v,c,d,p,cto),
          cf_to_idx_emb(n,size,U,s,bij,root_v,c,d,p,cof),hcr)
      )

def check_to_ren_groups(+n: Nat, +size: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +tables: DecidableTables<n,size>,
    +hok: {Checker.check_groups(n,size,m,encode(n,size,root_v,tables)) == True{} : Bool},
    dec: DecidableConfig<n,size,U,s,bij,root_v,tables>) ->
    Structural.Groups(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v)):
  match dec:
    case DecidableConfig{hto,hof,cto,cof,dto,dof}:
      +c: Candidate.Candidate<n,size> = encode(n,size,root_v,tables)
      d => hconc => p => hp_mem => (
        +hd: {Checker.groups_flag(n,size,m,c,d,Core.row_abstract(n,m,d)) == True{} : Bool} =
          Correctness.all_q3_decl_at(n,size,m,c,Checker.Q3Groups{},hok,d)
        +hq0: {Checker.all_q0_obj(n,size,m,c,Checker.Q0Group{d}) == True{} : Bool} =
          Equal.trans(Bool,
            Checker.all_q0_obj(n,size,m,c,Checker.Q0Group{d}),
            Checker.groups_flag(n,size,m,c,d,Core.row_abstract(n,m,d)),True{},
            Equal.cong(Bool,Bool,b => Checker.groups_flag(n,size,m,c,d,b),
              False{},Core.row_abstract(n,m,d),
              Equal.sym(Bool,Core.row_abstract(n,m,d),False{},hconc)),hd)
        +hcr: {Count.count_in_range_bool(Core.group_at(n,m,d),Count.child_count(n,size,m,c,d,p)) == True{} : Bool} =
          DecideWF.imp_sound(Candidate.head_bit(n,size,c,d,p),
            Count.count_in_range_bool(Core.group_at(n,m,d),Count.child_count(n,size,m,c,d,p)),
            Correctness.all_q0_obj_at(n,size,m,c,Checker.Q0Group{d},hq0,p),
            hof(d,p,hp_mem))
        count_bool_to_range_in(
          Structural.ChildFiber<n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p>,
          Index.At(size),
          Structural.child_fiber_key(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v),d,p),
          Count.child_count(n,size,m,c,d,p),Core.group_at(n,m,d),
          idx_to_chf_emb(n,size,U,m,s,bij,root_v,c,d,p,cto),
          chf_to_idx_emb(n,size,U,m,s,bij,root_v,c,d,p,cof),hcr)
      )

def check_to_ren_dd_step(+n: Nat, +size: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +c: Candidate.Candidate<n,size>, +d: Index.At(n), +e: Index.At(n), +x: Index.At(size),
    hdx: Structural.InHead(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),d,x),
    hex: Structural.InHead(n,Index.At(size),Structural.rename(n,U,Index.At(size),s,bij,root_v),e,x),
    hof: HeadOf(n,size,U,s,bij,root_v,c),
    sp: Either<&2,&2,
      {Bool.or(Core.decide_ancestor(n,m,d,e),Core.decide_ancestor(n,m,e,d)) == True{} : Bool},
      {Checker.all_q0_obj(n,size,m,c,Checker.Q0DisjPair{d,e}) == True{} : Bool}>) ->
    Either<&2,&2,Core.Ancestor<n,m,d,e>,Core.Ancestor<n,m,e,d>>:
  match sp:
    case Inl{hanc}:
      Correctness.decl_disj_sound_or2(n,m,d,e,
        Correctness.or_split(Core.decide_ancestor(n,m,d,e),Core.decide_ancestor(n,m,e,d),hanc))
    case Inr{hdisj}:
      Index.absurd(Either<&2,&2,Core.Ancestor<n,m,d,e>,Core.Ancestor<n,m,e,d>>,
        Correctness.not_sound(
          Bool.and(Candidate.head_bit(n,size,c,d,x),Candidate.head_bit(n,size,c,e,x)),
          Correctness.all_q0_obj_at(n,size,m,c,Checker.Q0DisjPair{d,e},hdisj,x),
          check_to_ren_two_head_bits(n,size,U,s,bij,root_v,c,d,e,x,
            Candidate.head_bit(n,size,c,d,x),{==},hdx,hex,hof)))

def check_to_ren_disjoint(+n: Nat, +size: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +tables: DecidableTables<n,size>,
    +hok: {Checker.check_declaration_disjoint(n,size,m,encode(n,size,root_v,tables)) == True{} : Bool},
    dec: DecidableConfig<n,size,U,s,bij,root_v,tables>) ->
    Structural.DeclarationDisjoint(n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v)):
  match dec:
    case DecidableConfig{hto,hof,cto,cof,dto,dof}:
      +c: Candidate.Candidate<n,size> = encode(n,size,root_v,tables)
      d => e => x => hdx => hex => (
        +hd: {Checker.all_q1_decl(n,size,m,c,Checker.Q1DeclDisjE{d}) == True{} : Bool} =
          Correctness.all_q3_decl_at(n,size,m,c,Checker.Q3DeclDisjoint{},hok,d)
        +he: {Checker.eval_q1_decl(n,size,m,c,Checker.Q1DeclDisjE{d},e) == True{} : Bool} =
          Correctness.all_q1_decl_at(n,size,m,c,Checker.Q1DeclDisjE{d},hd,e)
        check_to_ren_dd_step(n,size,U,m,s,bij,root_v,c,d,e,x,hdx,hex,hof,
          Correctness.or_split(Bool.or(Core.decide_ancestor(n,m,d,e),Core.decide_ancestor(n,m,e,d)),
            Checker.all_q0_obj(n,size,m,c,Checker.Q0DisjPair{d,e}),he))
      )

def check_to_ren_satisfies(+n: Nat, +size: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>, +root_v: Index.At(size),
    +tables: DecidableTables<n,size>,
    +hok: {Checker.check_occ(n,size,m,encode(n,size,root_v,tables)) == True{} : Bool},
    decs: Structural.Copies(13n,DecidableConfig<n,size,U,s,bij,root_v,tables>)) ->
    Structural.StructuralSatisfies<n,Index.At(size),m,Structural.rename(n,U,Index.At(size),s,bij,root_v)>:
  match decs:
    case (d1,(d2,(d3,(d4,(d5,(d6,(d7,(d8,(d9,(d10,(d11,(d12,(d13,rest))))))))))))):
      +c: Candidate.Candidate<n,size> = encode(n,size,root_v,tables)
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
      +h1c: {Checker.all_q3_decl(n,size,m,c,Checker.Q3ContainsTyped{}) == True{} : Bool} =
        Lookup.and_left(Checker.all_q3_decl(n,size,m,c,Checker.Q3ContainsTyped{}),
          Checker.all_q3_decl(n,size,m,c,Checker.Q3DerefTyped{}),h1)
      +h1d: {Checker.all_q3_decl(n,size,m,c,Checker.Q3DerefTyped{}) == True{} : Bool} =
        Lookup.and_right(Checker.all_q3_decl(n,size,m,c,Checker.Q3ContainsTyped{}),
          Checker.all_q3_decl(n,size,m,c,Checker.Q3DerefTyped{}),h1)
      Structural.StructuralSatisfies{
        (check_to_ren_ctyped(n,size,U,m,s,bij,root_v,tables,h1c,d1),
         check_to_ren_dtyped(n,size,U,m,s,bij,root_v,tables,h1d,d2)),
        check_to_ren_rooted(n,size,U,m,s,bij,root_v,tables,h2,d3,d4),
        check_to_ren_inherits(n,size,U,m,s,bij,root_v,tables,h3,d5),
        check_to_ren_abstracts(n,size,U,m,s,bij,root_v,tables,h4,d6,d7),
        check_to_ren_parents(n,size,U,m,s,bij,root_v,tables,h5,d8),
        check_to_ren_references(n,size,U,m,s,bij,root_v,tables,h6,d9),
        check_to_ren_keys(n,size,U,m,s,bij,root_v,tables,h7,d10),
        check_to_ren_multiplicities(n,size,U,m,s,bij,root_v,tables,h8,d11),
        check_to_ren_groups(n,size,U,m,s,bij,root_v,tables,h9,d12),
        check_to_ren_disjoint(n,size,U,m,s,bij,root_v,tables,h10,d13)
      }

# [proof->req~clafer-structural-satisfaction~1]
def representable_to(+n: Nat, +size: Nat, -U: Data,
    +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +bij: Structural.AmbientBijection<U,Index.At(size)>,
    +root_v: Index.At(size),
    +hroot: Structural.BijectionRel(U,Index.At(size),bij,Structural.config_root(n,U,s),root_v),
    +tables: DecidableTables<n,size>,
    bvs: Structural.Copies(18n,Structural.BijectionValid<U,Index.At(size),bij>),
    decs: Structural.Copies(13n,DecidableConfig<n,size,U,s,bij,root_v,tables>),
    sat_c: Structural.StructuralSatisfies<n,Index.At(size),m,
      Candidate.realize(n,size,encode(n,size,root_v,tables))>) ->
    Structural.StructuralSatisfies<n,U,m,s>:
  Structural.structural_rename_backward(n,U,Index.At(size),m,s,bij,root_v,hroot,bvs,
    check_to_ren_satisfies(n,size,U,m,s,bij,root_v,tables,
      Correctness.checks_complete(n,size,m,encode(n,size,root_v,tables),sat_c),decs))

# ============================================================================
# Section 5: Whole-Model Finite Representability (Normalization + Encode)
# ============================================================================

# [proof->req~clafer-structural-satisfaction~1]
def finite_model_representable(+n: Nat, +size: Nat, -U: Data,
    +m: Core.Core<n>, +wf: Core.WellFormed<n,m>, +sup: Core.Supported<n,m>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: Normalization.ModelTable<n,U>, +root: U,
    +aligned: Normalization.TableAligned(n,U,m,g,tab),
    glob: Bridge.GlobalConditions(n,U,m,Normalization.normalize_code(n,U,tab,root)),
    adms: Structural.Copies(941n,Normalization.NormAdm(n,U,m,g)),
    bti1: Normalization.BatchTableInputs(n,U,tab),
    bti2: Normalization.BatchTableInputs(n,U,tab),
    models: Structural.Copies(63n,Bridge.LocalIsModel(n,U,m,g)),
    iws: Structural.Copies(16n,Normalization.LocalInverseWitnesses(n,U,m,g)),
    +bij: Structural.AmbientBijection<U,Index.At(size)>,
    +root_v: Index.At(size),
    +hroot: Structural.BijectionRel(U,Index.At(size),bij,
      Structural.config_root(n,U,Normalization.normalize_code(n,U,tab,root)),root_v),
    +tables: DecidableTables<n,size>,
    bvs: Structural.Copies(18n,Structural.BijectionValid<U,Index.At(size),bij>),
    dec_equiv: DecidableConfig<n,size,U,Normalization.normalize_code(n,U,tab,root),bij,root_v,tables>,
    dec_sat: DecidableConfig<n,size,U,Normalization.normalize_code(n,U,tab,root),bij,root_v,tables>) ->
    (&c: Candidate.Candidate<n,size> ->
      (ConfigEquiv<n,Index.At(size),Candidate.realize(n,size,c),
         Structural.rename(n,U,Index.At(size),Normalization.normalize_code(n,U,tab,root),bij,root_v)> &
       {Checker.check_occ(n,size,m,c) == True{} : Bool})):
  +s: Structural.Configuration<n,U> = Normalization.normalize_code(n,U,tab,root)
  +c: Candidate.Candidate<n,size> = encode(n,size,root_v,tables)
  (c,
   (realize_encode_equiv(n,size,U,s,bij,root_v,tables,dec_equiv),
    Correctness.checks_complete(n,size,m,c,
      representable_of(n,size,U,m,s,bij,root_v,hroot,tables,bvs,dec_sat,
        Normalization.normalize_satisfies(n,U,m,wf,sup,g,tab,root,aligned,glob,adms,bti1,bti2,models,iws)))))
