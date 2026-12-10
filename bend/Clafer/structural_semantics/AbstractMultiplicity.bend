import Base
import ./Core.bend as Core
import ./Structural.bend as Structural
import ../../DPGraph/admitted/Span.bend as Ends
import ../../DPGraph/isomorphism/Iso.bend as Iso
import ../../DPGraph/multiplicity/Batch.bend as Batch
import ../../DPGraph/multiplicity/BatchedIso.bend as BatchedIso
import ../../DPGraph/multiplicity/Embedding.bend as Embedding
import ../../DPGraph/multiplicity/Finite.bend as Finite
import ../../DPGraph/multiplicity/Range.bend as Range
import ../../DPGraph/navigation/FiniteEmbedding.bend as FiniteEmbedding
import ../../DPGraph/navigation/FiniteOrder.bend as Order
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Builtin

# SoSyM §5.2, §5.3.4, §5.5 and #193: authored aggregate multiplicity on
# abstract declarations (parentless Global vs parented PerParent).

def unrestricted() -> Builtin.Range:
  Builtin.Range{0n,Builtin.Unbounded{}}

# [impl->req~abstract-multiplicity~1]
def range(authored: Maybe<&2,Builtin.Range>) -> Builtin.Range:
  match authored:
    case None{}: unrestricted()
    case Some{r}: r

type HeadMember<-n: Nat, -U: Data, -s: Structural.Configuration<n,U>, -d: Index.At(n)> is Data:
  HeadMember{
    +obj: U,
    +mem: Structural.InHead(n,U,s,d,obj)
  }

def head_member_obj(-n: Nat, -U: Data, -s: Structural.Configuration<n,U>, -d: Index.At(n),
    w: HeadMember<n,U,s,d>) -> U:
  match w:
    case HeadMember{obj,mem}: obj

def head_member_key(-n: Nat, -U: Data, -s: Structural.Configuration<n,U>, -d: Index.At(n)) ->
    Fn.Code<HeadMember<n,U,s,d>,U>:
  Fn.Code{head_member_obj(n,U,s,d)}

# [impl->req~abstract-multiplicity~1]
def Global(+n: Nat, -U: Data, +s: Structural.Configuration<n,U>, +d: Index.At(n), +r: Builtin.Range) -> Type:
  Range.InRange(HeadMember<n,U,s,d>,U,head_member_key(n,U,s,d),r)

# [impl->req~abstract-multiplicity~1]
def PerParent(+n: Nat, -U: Data, +s: Structural.Configuration<n,U>,
    +d: Index.At(n), +parent_d: Index.At(n), +r: Builtin.Range) -> Type:
  @+p: U -> Structural.InHead(n,U,s,parent_d,p) ->
    Range.InRange(Structural.ContainsFiber<n,U,s,d,p>,U,Structural.contains_fiber_key(n,U,s,d,p),r)

def HoldsAt(+n: Nat, -U: Data, +par_opt: Maybe<&2,Index.At(n)>, +r: Builtin.Range,
    +s: Structural.Configuration<n,U>, +d: Index.At(n)) -> Type:
  match par_opt:
    case None{}: Global(n,U,s,d,r)
    case Some{p}: PerParent(n,U,s,d,p,r)

# [impl->req~abstract-multiplicity~1]
def Holds(+n: Nat, -U: Data,
    +parents: Finite.Vec(Maybe<&2,Index.At(n)>,n),
    +abstracts: Finite.Vec(Bool,n),
    +authored: Finite.Vec(Maybe<&2,Builtin.Range>,n),
    +s: Structural.Configuration<n,U>) -> Type:
  @+d: Index.At(n) -> {Finite.get(Bool,n,abstracts,d) == True{} : Bool} ->
    HoldsAt(n,U,
      Finite.get(Maybe<&2,Index.At(n)>,n,parents,d),
      range(Finite.get(Maybe<&2,Builtin.Range>,n,authored,d)),
      s,d)

# [proof->req~abstract-multiplicity~1]
def unrestricted_holds(-H: Data, -I: Data, +key: Fn.Code<H,I>) -> Range.InRange(H,I,key,unrestricted()):
  Range.zero_unbounded(H,I,key)

def none_ranges(+k: Nat) -> Finite.Vec(Maybe<&2,Builtin.Range>,k):
  match k:
    case 0n: Unit{}
    case 1n+p: Finite.Cell{None{},none_ranges(p)}

def get_none_ranges(+k: Nat, +i: Index.At(k)) ->
    {Finite.get(Maybe<&2,Builtin.Range>,k,none_ranges(k),i) == None{} : Maybe<&2,Builtin.Range>}:
  match k:
    case 0n:
      Index.absurd({Finite.get(Maybe<&2,Builtin.Range>,0n,none_ranges(0n),i) == None{} : Maybe<&2,Builtin.Range>},i)
    case 1n+p:
      match i:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{j}: get_none_ranges(p,j)

def holds_at_unrestricted(+n: Nat, -U: Data, +par_opt: Maybe<&2,Index.At(n)>,
    +s: Structural.Configuration<n,U>, +d: Index.At(n)) ->
    HoldsAt(n,U,par_opt,unrestricted(),s,d):
  match par_opt:
    case None{}: unrestricted_holds(HeadMember<n,U,s,d>,U,head_member_key(n,U,s,d))
    case Some{par_d}:
      p => hp =>
        unrestricted_holds(Structural.ContainsFiber<n,U,s,d,p>,U,Structural.contains_fiber_key(n,U,s,d,p))

def cast_holds_at_range(+n: Nat, -U: Data, +par_opt: Maybe<&2,Index.At(n)>,
    -r1: Builtin.Range, -r2: Builtin.Range, +s: Structural.Configuration<n,U>, +d: Index.At(n),
    eq: {r1 == r2 : Builtin.Range}, h: HoldsAt(n,U,par_opt,r1,s,d)) ->
    HoldsAt(n,U,par_opt,r2,s,d):
  %eq : HoldsAt(n,U,par_opt,_,s,d)
  h

# [proof->req~abstract-multiplicity~1]
def omitted(+n: Nat, -U: Data,
    +parents: Finite.Vec(Maybe<&2,Index.At(n)>,n),
    +abstracts: Finite.Vec(Bool,n),
    +s: Structural.Configuration<n,U>) ->
    Holds(n,U,parents,abstracts,none_ranges(n),s):
  d => habs =>
    cast_holds_at_range(n,U,Finite.get(Maybe<&2,Index.At(n)>,n,parents,d),
      unrestricted(),range(Finite.get(Maybe<&2,Builtin.Range>,n,none_ranges(n),d)),s,d,
      Equal.sym(Builtin.Range,
        range(Finite.get(Maybe<&2,Builtin.Range>,n,none_ranges(n),d)),unrestricted(),
        Equal.cong(Maybe<&2,Builtin.Range>,Builtin.Range,range,
          Finite.get(Maybe<&2,Builtin.Range>,n,none_ranges(n),d),None{},
          get_none_ranges(n,d))),
      holds_at_unrestricted(n,U,Finite.get(Maybe<&2,Index.At(n)>,n,parents,d),s,d))

# Finite cardinality reduction (global_fin_to/of and per_parent_fin_to/of).
def CountInRange(r: Builtin.Range, k: Nat) -> Type:
  match r:
    case Builtin.Range{lo,Builtin.Finite{hi}}:
      Order.LE(lo,k) & Order.LE(k,hi)
    case Builtin.Range{lo,Builtin.Unbounded{}}:
      Order.LE(lo,k)

def fin_in_range_to(+r: Builtin.Range, +k: Nat,
    bounds: Range.InRange(Index.At(k),Index.At(k),Fn.identity(Index.At(k)),r)) ->
    CountInRange(r,k):
  match r:
    case Builtin.Range{lo,Builtin.Finite{hi}}:
      match bounds:
        case (elo,ehi):
          (FiniteEmbedding.to_le(lo,k,elo),FiniteEmbedding.to_le(k,hi,ehi))
    case Builtin.Range{lo,Builtin.Unbounded{}}:
      match bounds:
        case (elo,ehi):
          FiniteEmbedding.to_le(lo,k,elo)

def fin_in_range_of(+r: Builtin.Range, +k: Nat, c: CountInRange(r,k)) ->
    Range.InRange(Index.At(k),Index.At(k),Fn.identity(Index.At(k)),r):
  match r:
    case Builtin.Range{lo,Builtin.Finite{hi}}:
      match c:
        case (hlo,hhi):
          (FiniteEmbedding.of_le(lo,k,hlo),FiniteEmbedding.of_le(k,hi,hhi))
    case Builtin.Range{lo,Builtin.Unbounded{}}:
      (FiniteEmbedding.of_le(lo,k,c),Unit{})

# [proof->req~abstract-multiplicity~1]
def global_fin_to(+n: Nat, -U: Data, +s: Structural.Configuration<n,U>, +d: Index.At(n),
    +r: Builtin.Range, +k: Nat,
    e1: BatchedIso.Iso<Unit,Unit,HeadMember<n,U,s,d>,Index.At(k),U,Index.At(k),
      Embedding.point(HeadMember<n,U,s,d>),Embedding.point(Index.At(k)),
      head_member_key(n,U,s,d),Fn.identity(Index.At(k))>,
    e2: BatchedIso.Iso<Unit,Unit,HeadMember<n,U,s,d>,Index.At(k),U,Index.At(k),
      Embedding.point(HeadMember<n,U,s,d>),Embedding.point(Index.At(k)),
      head_member_key(n,U,s,d),Fn.identity(Index.At(k))>,
    g: Global(n,U,s,d,r)) -> CountInRange(r,k):
  fin_in_range_to(r,k,
    Range.iso_forward(Unit,Unit,HeadMember<n,U,s,d>,Index.At(k),U,Index.At(k),
      Embedding.point(HeadMember<n,U,s,d>),Embedding.point(Index.At(k)),
      head_member_key(n,U,s,d),Fn.identity(Index.At(k)),r,e1,e2,g))

# [proof->req~abstract-multiplicity~1]
def global_fin_of(+n: Nat, -U: Data, +s: Structural.Configuration<n,U>, +d: Index.At(n),
    +r: Builtin.Range, +k: Nat,
    e1: BatchedIso.Iso<Unit,Unit,HeadMember<n,U,s,d>,Index.At(k),U,Index.At(k),
      Embedding.point(HeadMember<n,U,s,d>),Embedding.point(Index.At(k)),
      head_member_key(n,U,s,d),Fn.identity(Index.At(k))>,
    e2: BatchedIso.Iso<Unit,Unit,HeadMember<n,U,s,d>,Index.At(k),U,Index.At(k),
      Embedding.point(HeadMember<n,U,s,d>),Embedding.point(Index.At(k)),
      head_member_key(n,U,s,d),Fn.identity(Index.At(k))>,
    c: CountInRange(r,k)) -> Global(n,U,s,d,r):
  Range.iso_backward(Unit,Unit,HeadMember<n,U,s,d>,Index.At(k),U,Index.At(k),
    Embedding.point(HeadMember<n,U,s,d>),Embedding.point(Index.At(k)),
    head_member_key(n,U,s,d),Fn.identity(Index.At(k)),r,e1,e2,fin_in_range_of(r,k,c))

# [proof->req~abstract-multiplicity~1]
def per_parent_fin_at_to(+n: Nat, -U: Data, +s: Structural.Configuration<n,U>,
    +d: Index.At(n), +r: Builtin.Range, +p: U, +k: Nat,
    e1: BatchedIso.Iso<Unit,Unit,Structural.ContainsFiber<n,U,s,d,p>,Index.At(k),U,Index.At(k),
      Embedding.point(Structural.ContainsFiber<n,U,s,d,p>),Embedding.point(Index.At(k)),
      Structural.contains_fiber_key(n,U,s,d,p),Fn.identity(Index.At(k))>,
    e2: BatchedIso.Iso<Unit,Unit,Structural.ContainsFiber<n,U,s,d,p>,Index.At(k),U,Index.At(k),
      Embedding.point(Structural.ContainsFiber<n,U,s,d,p>),Embedding.point(Index.At(k)),
      Structural.contains_fiber_key(n,U,s,d,p),Fn.identity(Index.At(k))>,
    bounds: Range.InRange(Structural.ContainsFiber<n,U,s,d,p>,U,Structural.contains_fiber_key(n,U,s,d,p),r)) ->
    CountInRange(r,k):
  fin_in_range_to(r,k,
    Range.iso_forward(Unit,Unit,Structural.ContainsFiber<n,U,s,d,p>,Index.At(k),U,Index.At(k),
      Embedding.point(Structural.ContainsFiber<n,U,s,d,p>),Embedding.point(Index.At(k)),
      Structural.contains_fiber_key(n,U,s,d,p),Fn.identity(Index.At(k)),r,e1,e2,bounds))

# [proof->req~abstract-multiplicity~1]
def per_parent_fin_at_of(+n: Nat, -U: Data, +s: Structural.Configuration<n,U>,
    +d: Index.At(n), +r: Builtin.Range, +p: U, +k: Nat,
    e1: BatchedIso.Iso<Unit,Unit,Structural.ContainsFiber<n,U,s,d,p>,Index.At(k),U,Index.At(k),
      Embedding.point(Structural.ContainsFiber<n,U,s,d,p>),Embedding.point(Index.At(k)),
      Structural.contains_fiber_key(n,U,s,d,p),Fn.identity(Index.At(k))>,
    e2: BatchedIso.Iso<Unit,Unit,Structural.ContainsFiber<n,U,s,d,p>,Index.At(k),U,Index.At(k),
      Embedding.point(Structural.ContainsFiber<n,U,s,d,p>),Embedding.point(Index.At(k)),
      Structural.contains_fiber_key(n,U,s,d,p),Fn.identity(Index.At(k))>,
    c: CountInRange(r,k)) ->
    Range.InRange(Structural.ContainsFiber<n,U,s,d,p>,U,Structural.contains_fiber_key(n,U,s,d,p),r):
  Range.iso_backward(Unit,Unit,Structural.ContainsFiber<n,U,s,d,p>,Index.At(k),U,Index.At(k),
    Embedding.point(Structural.ContainsFiber<n,U,s,d,p>),Embedding.point(Index.At(k)),
    Structural.contains_fiber_key(n,U,s,d,p),Fn.identity(Index.At(k)),r,e1,e2,fin_in_range_of(r,k,c))

# Subview upper-limit inheritance (subview_upper) and super-chain inclusion (inherited_union).
def SameHeadObjs(-n: Nat, -U: Data, -s: Structural.Configuration<n,U>, -d: Index.At(n), -a: Index.At(n),
    len: Nat, xs: Finite.Vec(HeadMember<n,U,s,d>,len), ys: Finite.Vec(HeadMember<n,U,s,a>,len)) -> Data:
  match len:
    case 0n: Unit
    case 1n+q:
      match xs ys:
        case Finite.Cell{x,xt} Finite.Cell{y,yt}:
          Finite.Cell<{head_member_obj(n,U,s,d,x) == head_member_obj(n,U,s,a,y) : U},
            SameHeadObjs(n,U,s,d,a,q,xt,yt)>

def BatchHeadSubset(+n: Nat, -U: Data, +s: Structural.Configuration<n,U>, +d: Index.At(n), +a: Index.At(n)) -> Type:
  @+len: Nat -> @+xs: Finite.Vec(HeadMember<n,U,s,d>,len) ->
    (&ys: Finite.Vec(HeadMember<n,U,s,a>,len) -> SameHeadObjs(n,U,s,d,a,len,xs,ys))

def subview_rel(-n: Nat, -U: Data, -s: Structural.Configuration<n,U>, -d: Index.At(n), -a: Index.At(n),
    x: HeadMember<n,U,s,d>, y: HeadMember<n,U,s,a>) -> Data:
  {head_member_obj(n,U,s,d,x) == head_member_obj(n,U,s,a,y) : U}

def same_objs_to_related(-n: Nat, -U: Data, -s: Structural.Configuration<n,U>, -d: Index.At(n), -a: Index.At(n),
    +len: Nat, +xs: Finite.Vec(HeadMember<n,U,s,d>,len), +ys: Finite.Vec(HeadMember<n,U,s,a>,len),
    same: SameHeadObjs(n,U,s,d,a,len,xs,ys)) ->
    Batch.Related(Unit,Unit,HeadMember<n,U,s,d>,HeadMember<n,U,s,a>,
      Embedding.point(HeadMember<n,U,s,d>),Embedding.point(HeadMember<n,U,s,a>),
      Iso.Code{subview_rel(n,U,s,d,a)},len,xs,ys):
  match len:
    case 0n: Unit{}
    case 1n+q:
      match xs ys:
        case Finite.Cell{x,xt} Finite.Cell{y,yt}:
          match same:
            case Finite.Cell{eq,eqt}:
              Finite.Cell{
                Iso.Rel{Iso.Witness{eq},Ends.Ends{{==},{==}}},
                same_objs_to_related(n,U,s,d,a,q,xt,yt,eqt)
              }

def subview_batch_use(-n: Nat, -U: Data, -s: Structural.Configuration<n,U>, -d: Index.At(n), -a: Index.At(n),
    +len: Nat, +xs: Finite.Vec(HeadMember<n,U,s,d>,len),
    res: &ys: Finite.Vec(HeadMember<n,U,s,a>,len) -> SameHeadObjs(n,U,s,d,a,len,xs,ys)) ->
    Batch.ForwardAt(Unit,Unit,HeadMember<n,U,s,d>,HeadMember<n,U,s,a>,
      Embedding.point(HeadMember<n,U,s,d>),Embedding.point(HeadMember<n,U,s,a>),
      Iso.Code{subview_rel(n,U,s,d,a)},len,xs):
  match res:
    case (+ys,same): (ys,same_objs_to_related(n,U,s,d,a,len,xs,ys,same))

def subview_embedding(+n: Nat, -U: Data, +s: Structural.Configuration<n,U>, +d: Index.At(n), +a: Index.At(n),
    subset: BatchHeadSubset(n,U,s,d,a)) ->
    Embedding.Embedding<HeadMember<n,U,s,d>,HeadMember<n,U,s,a>,U,U,
      head_member_key(n,U,s,d),head_member_key(n,U,s,a)>:
  +rcode: Iso.Code<HeadMember<n,U,s,d>,HeadMember<n,U,s,a>> = Iso.Code{subview_rel(n,U,s,d,a)}
  Embedding.Embedding{
    rcode,
    len => xs => subview_batch_use(n,U,s,d,a,len,xs,subset(len,xs)),
    x1 => x2 => y1 => y2 => same => r1 => r2 =>
      Structural.with_iso_rel(Unit,Unit,HeadMember<n,U,s,d>,HeadMember<n,U,s,a>,
        Embedding.point(HeadMember<n,U,s,d>),Embedding.point(HeadMember<n,U,s,a>),
        rcode,x1,y1,{head_member_obj(n,U,s,a,y1) == head_member_obj(n,U,s,a,y2) : U},r1,c1 => e1 =>
      Structural.with_iso_rel(Unit,Unit,HeadMember<n,U,s,d>,HeadMember<n,U,s,a>,
        Embedding.point(HeadMember<n,U,s,d>),Embedding.point(HeadMember<n,U,s,a>),
        rcode,x2,y2,{head_member_obj(n,U,s,a,y1) == head_member_obj(n,U,s,a,y2) : U},r2,c2 => e2 =>
        Equal.trans(U,head_member_obj(n,U,s,a,y1),head_member_obj(n,U,s,d,x1),head_member_obj(n,U,s,a,y2),
          Equal.sym(U,head_member_obj(n,U,s,d,x1),head_member_obj(n,U,s,a,y1),
            Structural.unwrap_iso_witness(subview_rel(n,U,s,d,a,x1,y1),c1)),
          Equal.trans(U,head_member_obj(n,U,s,d,x1),head_member_obj(n,U,s,d,x2),head_member_obj(n,U,s,a,y2),
            same,Structural.unwrap_iso_witness(subview_rel(n,U,s,d,a,x2,y2),c2))))),
    x1 => x2 => y1 => y2 => same => r1 => r2 =>
      Structural.with_iso_rel(Unit,Unit,HeadMember<n,U,s,d>,HeadMember<n,U,s,a>,
        Embedding.point(HeadMember<n,U,s,d>),Embedding.point(HeadMember<n,U,s,a>),
        rcode,x1,y1,{head_member_obj(n,U,s,d,x1) == head_member_obj(n,U,s,d,x2) : U},r1,c1 => e1 =>
      Structural.with_iso_rel(Unit,Unit,HeadMember<n,U,s,d>,HeadMember<n,U,s,a>,
        Embedding.point(HeadMember<n,U,s,d>),Embedding.point(HeadMember<n,U,s,a>),
        rcode,x2,y2,{head_member_obj(n,U,s,d,x1) == head_member_obj(n,U,s,d,x2) : U},r2,c2 => e2 =>
        Equal.trans(U,head_member_obj(n,U,s,d,x1),head_member_obj(n,U,s,a,y1),head_member_obj(n,U,s,d,x2),
          Structural.unwrap_iso_witness(subview_rel(n,U,s,d,a,x1,y1),c1),
          Equal.trans(U,head_member_obj(n,U,s,a,y1),head_member_obj(n,U,s,a,y2),head_member_obj(n,U,s,d,x2),
            same,
            Equal.sym(U,head_member_obj(n,U,s,d,x2),head_member_obj(n,U,s,a,y2),
              Structural.unwrap_iso_witness(subview_rel(n,U,s,d,a,x2,y2),c2))))))
  }

# [proof->req~abstract-multiplicity~1]
def subview_upper(+n: Nat, -U: Data, +s: Structural.Configuration<n,U>, +d: Index.At(n), +a: Index.At(n),
    -lo: Nat, +hi: Nat,
    subset: BatchHeadSubset(n,U,s,d,a),
    bound: Global(n,U,s,a,Builtin.Range{lo,Builtin.Finite{hi}})) ->
    Embedding.Embedding<HeadMember<n,U,s,d>,Index.At(hi),U,Index.At(hi),
      head_member_key(n,U,s,d),Fn.identity(Index.At(hi))>:
  match bound:
    case (lo_emb,hi_emb):
      Range.upper_transport(HeadMember<n,U,s,a>,HeadMember<n,U,s,d>,U,U,
        head_member_key(n,U,s,a),head_member_key(n,U,s,d),Builtin.Finite{hi},
        subview_embedding(n,U,s,d,a,subset),hi_emb)

# [proof->req~abstract-multiplicity~1]
def inherited_union_to(+n: Nat, -U: Data, +m: Core.Core<n>, +wf: Core.WellFormed<n,m>,
    +s: Structural.Configuration<n,U>,
    inh_tab: Core.AllIndex(n,v => Structural.InheritsAt(n,U,m,s,v)),
    +d: Index.At(n), +a: Index.At(n), +path: Core.Ancestor<n,m,d,a>, +x: U,
    u: Either<&1,&1,Structural.InHead(n,U,s,d,x),Structural.InHead(n,U,s,a,x)>) ->
    Structural.InHead(n,U,s,a,x):
  match u:
    case Inl{hdx}: Structural.inherits_ancestor(n,U,m,wf,s,d,a,path,x,hdx,inh_tab)
    case Inr{hax}: hax

# [proof->req~abstract-multiplicity~1]
def inherited_union_of(+n: Nat, -U: Data, +s: Structural.Configuration<n,U>,
    -d: Index.At(n), +a: Index.At(n), -x: U,
    hax: Structural.InHead(n,U,s,a,x)) ->
    Either<&1,&1,Structural.InHead(n,U,s,d,x),Structural.InHead(n,U,s,a,x)>:
  Inr{hax}

# [proof->req~abstract-multiplicity~1]
def per_parent_of_multiplicities(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    h: Structural.Multiplicities(n,U,m,s),
    +d: Index.At(n), +p: Index.At(n),
    hpar: {Core.row_parent(n,m,d) == Some{p} : Maybe<&2,Index.At(n)>}) ->
    PerParent(n,U,s,d,p,Core.row_mult(n,m,d)):
  h(d,p,hpar)
