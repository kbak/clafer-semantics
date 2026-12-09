import Base
import ../semantic/Function.bend as Fn
import ../admitted/Span.bend as Ends
import ../support/Core.bend as Key
import ../isomorphism/Iso.bend as Iso
import ../signature/Index.bend as Index
import ../signature/Vocabulary.bend as Vocabulary
import ../multiplicity/Finite.bend as Finite
import ../multiplicity/Batch.bend as Batch
import ../multiplicity/Embedding.bend as Embedding
import ../multiplicity/Range.bend as Range

# SoSyM Table 3/A.1: exactly one represented link.
# Equality compares semantic keys, without equating support certificates.
def range() -> Vocabulary.Range:
  Vocabulary.Range{1n,Vocabulary.Finite{1n}}

def Single(-H: Data, -I: Data, -key: Fn.Code<H,I>) -> Type:
  @+x: H -> @+y: H -> Key.Same(H,I,key,x,y)

def index_single(+x: Index.At(1n), +y: Index.At(1n)) -> {x == y : Index.At(1n)}:
  match x y:
    case Index.ZeroIndex{} Index.ZeroIndex{}:
      {==}
    case Index.ZeroIndex{} Index.NextIndex{z}:
      match z:
    case Index.NextIndex{z} y:
      match z:

def inhabited_result(-H: Data, -I: Data, -key: Fn.Code<H,I>, -relation: Iso.Code<Index.At(1n),H>,
                       result: Iso.ForwardAt(Unit,Unit,Index.At(1n),H,Embedding.point(Index.At(1n)),Embedding.point(H),relation,Index.zero(0n))) -> H:
  match result:
    case (h,rel):
      h

# [proof->req~reusable-span-laws~1]
# [proof->req~predicate-multiplicity~1]
def to_inhabited(-H: Data, -I: Data, +key: Fn.Code<H,I>, bounds: Range.InRange(H,I,key,range())) -> H:
  match bounds:
    case (lo,hi):
      inhabited_result(H,I,key,Embedding.code(Index.At(1n),H,Index.At(1n),I,Fn.identity(Index.At(1n)),key,lo),
        Embedding.forward(Index.At(1n),H,Index.At(1n),I,Fn.identity(Index.At(1n)),key,lo,Index.zero(0n)))

def single_result(-H: Data, -I: Data, +key: Fn.Code<H,I>, +relation: Iso.Code<H,Index.At(1n)>, +x: H, +y: H,
                    into: Iso.Into(Unit,Unit,H,Index.At(1n),I,Index.At(1n),Embedding.point(H),Embedding.point(Index.At(1n)),key,Fn.identity(Index.At(1n)),relation),
                    result: Iso.PairAt(Unit,Unit,H,Index.At(1n),Embedding.point(H),Embedding.point(Index.At(1n)),relation,x,y)) -> Key.Same(H,I,key,x,y):
  match result:
    case (+i,(+j,(first,second))):
      into(x,y,i,j,index_single(i,j),first,second)

def upper_single(-H: Data, -I: Data, +key: Fn.Code<H,I>, upper: Range.Upper(H,I,key,Vocabulary.Finite{1n})) -> Single(H,I,key):
  match upper:
    case Embedding.Embedding{relation,forth,out,into}:
      x => y => single_result(H,I,key,relation,x,y,into,Batch.forth_pair(Unit,Unit,H,Index.At(1n),Embedding.point(H),Embedding.point(Index.At(1n)),relation,forth,x,y))

# A single exact-one certificate exposes both the actual support and uniqueness.
# [proof->req~reusable-span-laws~1]
def characterize(-H: Data, -I: Data, +key: Fn.Code<H,I>, bounds: Range.InRange(H,I,key,range())) -> H & Single(H,I,key):
  match bounds:
    case (lo,hi):
      (inhabited_result(H,I,key,Embedding.code(Index.At(1n),H,Index.At(1n),I,Fn.identity(Index.At(1n)),key,lo),
        Embedding.forward(Index.At(1n),H,Index.At(1n),I,Fn.identity(Index.At(1n)),key,lo,Index.zero(0n))),upper_single(H,I,key,hi))

# [proof->req~reusable-span-laws~1]
# [proof->req~predicate-multiplicity~1]
def to_single(-H: Data, -I: Data, +key: Fn.Code<H,I>, bounds: Range.InRange(H,I,key,range())) -> Single(H,I,key):
  match bounds:
    case (lo,hi):
      upper_single(H,I,key,hi)

def repeat(-H: Data, +h: H, n: Nat) -> Finite.Vec(H,n):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      Finite.Cell{h,repeat(H,h,p)}

def lower_code(-H: Data, -h: H) -> Iso.Code<Index.At(1n),H>:
  Iso.Code{x => y => {y == h : H}}

def lower_batch(-H: Data, +h: H, +n: Nat, +xs: Finite.Vec(Index.At(1n),n)) ->
    Batch.Related(Unit,Unit,Index.At(1n),H,Embedding.point(Index.At(1n)),Embedding.point(H),lower_code(H,h),n,xs,repeat(H,h,n)):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      match xs:
        case Finite.Cell{x,xt}:
          Finite.Cell{Iso.Rel{Iso.Witness{{==}},Ends.Ends{{==},{==}}},lower_batch(H,h,p,xt)}

def lower_out(-H: Data, -I: Data, +key: Fn.Code<H,I>, -h: H, -x: Index.At(1n), -x2: Index.At(1n), -y: H, -y2: H,
                first: Iso.Rel<Unit,Unit,Index.At(1n),H,Embedding.point(Index.At(1n)),Embedding.point(H),lower_code(H,h),x,y>,
                second: Iso.Rel<Unit,Unit,Index.At(1n),H,Embedding.point(Index.At(1n)),Embedding.point(H),lower_code(H,h),x2,y2>) -> Key.Same(H,I,key,y,y2):
  match key:
    case Fn.Code{f}:
      match first second:
        case Iso.Rel{Iso.Witness{yh},ends} Iso.Rel{Iso.Witness{yh2},ends2}:
          Equal.cong(H,I,f,y,y2,Equal.trans(H,y,h,y2,yh,Equal.sym(H,y2,h,yh2)))

# [proof->req~predicate-multiplicity~1]
def lower(-H: Data, -I: Data, +key: Fn.Code<H,I>, +h: H) -> Range.Lower(H,I,key,1n):
  Embedding.Embedding{lower_code(H,h),
    n => xs => (repeat(H,h,n),lower_batch(H,h,n,xs)),
    x => x2 => y => y2 => same => first => second => lower_out(H,I,key,h,x,x2,y,y2,first,second),
    x => x2 => y => y2 => same => first => second => index_single(x,x2)}

def upper_code(-H: Data) -> Iso.Code<H,Index.At(1n)>:
  Iso.Code{x => y => Unit}

def upper_batch(-H: Data, +n: Nat, +xs: Finite.Vec(H,n)) ->
    Batch.Related(Unit,Unit,H,Index.At(1n),Embedding.point(H),Embedding.point(Index.At(1n)),upper_code(H),n,xs,repeat(Index.At(1n),Index.zero(0n),n)):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      match xs:
        case Finite.Cell{x,xt}:
          Finite.Cell{Iso.Rel{Iso.Witness{Unit{}},Ends.Ends{{==},{==}}},upper_batch(H,p,xt)}

# [proof->req~predicate-multiplicity~1]
def upper(-H: Data, -I: Data, +key: Fn.Code<H,I>, single: Single(H,I,key)) -> Range.Upper(H,I,key,Vocabulary.Finite{1n}):
  Embedding.Embedding{upper_code(H),
    n => xs => (repeat(Index.At(1n),Index.zero(0n),n),upper_batch(H,n,xs)),
    x => x2 => y => y2 => same => first => second => index_single(y,y2),
    x => x2 => y => y2 => same => first => second => single(x,x2)}

# [proof->req~reusable-span-laws~1]
# [proof->req~predicate-multiplicity~1]
def of_inhabited_single(-H: Data, -I: Data, +key: Fn.Code<H,I>, +h: H, single: Single(H,I,key)) -> Range.InRange(H,I,key,range()):
  (lower(H,I,key,h),upper(H,I,key,single))
