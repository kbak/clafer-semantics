import Base
import ../structural_semantics/Structural.bend as Structural
import ../../FormalCD/reification/BooleanPaths.bend as BooleanPaths
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/admitted/Pair.bend as Pair
import ../../DPGraph/inclusion/Ambient.bend as Ambient
import ../../DPGraph/multiplicity/Finite.bend as Finite
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/signature/Index.bend as Index

# SoSyM §6.1–6.2; Clafer.Verification.Finite (Candidate, realize):
# Finite relational candidate tables over canonical Index.At(size) object IDs,
# subset-carrier realization into Structural.Configuration<n, Index.At(size)>,
# admission validity, and constructive bit-membership equivalences.

# [impl->req~clafer-finite-checker~1]
type Candidate<+n: Nat, +size: Nat> is Data:
  Candidate{
    +root: Index.At(size),
    +head: Finite.Vec(Finite.Vec(Bool,size),n),
    +contains: Finite.Vec(Finite.Vec(Finite.Vec(Bool,size),size),n),
    +deref: Finite.Vec(Finite.Vec(Finite.Vec(Bool,size),size),n)
  }

# [impl->req~clafer-finite-checker~1]
type SizedCandidate<+n: Nat> is Data:
  SizedCandidate{
    +size: Nat,
    +cand: Candidate<n,size>
  }

def cand_root(-n: Nat, -size: Nat, c: Candidate<n,size>) -> Index.At(size):
  match c:
    case Candidate{r,h,cn,dr}: r

def cand_head(-n: Nat, -size: Nat, c: Candidate<n,size>) -> Finite.Vec(Finite.Vec(Bool,size),n):
  match c:
    case Candidate{r,h,cn,dr}: h

def cand_contains(-n: Nat, -size: Nat, c: Candidate<n,size>) ->
    Finite.Vec(Finite.Vec(Finite.Vec(Bool,size),size),n):
  match c:
    case Candidate{r,h,cn,dr}: cn

def cand_deref(-n: Nat, -size: Nat, c: Candidate<n,size>) ->
    Finite.Vec(Finite.Vec(Finite.Vec(Bool,size),size),n):
  match c:
    case Candidate{r,h,cn,dr}: dr

def sized_size(-n: Nat, sc: SizedCandidate<n>) -> Nat:
  match sc:
    case SizedCandidate{s,c}: s

def head_row(+n: Nat, +size: Nat, +c: Candidate<n,size>, +d: Index.At(n)) ->
    Finite.Vec(Bool,size):
  Finite.get(Finite.Vec(Bool,size),n,cand_head(n,size,c),d)

def contains_grid(+n: Nat, +size: Nat, +c: Candidate<n,size>, +d: Index.At(n)) ->
    Finite.Vec(Finite.Vec(Bool,size),size):
  Finite.get(Finite.Vec(Finite.Vec(Bool,size),size),n,cand_contains(n,size,c),d)

def deref_grid(+n: Nat, +size: Nat, +c: Candidate<n,size>, +d: Index.At(n)) ->
    Finite.Vec(Finite.Vec(Bool,size),size):
  Finite.get(Finite.Vec(Finite.Vec(Bool,size),size),n,cand_deref(n,size,c),d)

def contains_row(+n: Nat, +size: Nat, +c: Candidate<n,size>, +d: Index.At(n), +p: Index.At(size)) ->
    Finite.Vec(Bool,size):
  Finite.get(Finite.Vec(Bool,size),size,contains_grid(n,size,c,d),p)

def deref_row(+n: Nat, +size: Nat, +c: Candidate<n,size>, +d: Index.At(n), +x: Index.At(size)) ->
    Finite.Vec(Bool,size):
  Finite.get(Finite.Vec(Bool,size),size,deref_grid(n,size,c,d),x)

# [impl->req~clafer-finite-checker~1]
def head_bit(+n: Nat, +size: Nat, +c: Candidate<n,size>,
    +d: Index.At(n), +x: Index.At(size)) -> Bool:
  Finite.get(Bool,size,head_row(n,size,c,d),x)

# [impl->req~clafer-finite-checker~1]
def contains_bit(+n: Nat, +size: Nat, +c: Candidate<n,size>,
    +d: Index.At(n), +p: Index.At(size), +x: Index.At(size)) -> Bool:
  Finite.get(Bool,size,contains_row(n,size,c,d,p),x)

# [impl->req~clafer-finite-checker~1]
def deref_bit(+n: Nat, +size: Nat, +c: Candidate<n,size>,
    +d: Index.At(n), +x: Index.At(size), +t: Index.At(size)) -> Bool:
  Finite.get(Bool,size,deref_row(n,size,c,d,x),t)

# Subset carriers backed by boolean table rows/grids and BooleanPaths.true_unique.
type TrueIndex<-size: Nat, -row: Finite.Vec(Bool,size)> is Data:
  TrueIndex{
    +idx: Index.At(size),
    +ok: {Finite.get(Bool,size,row,idx) == True{} : Bool}
  }

def true_index_val(-size: Nat, -row: Finite.Vec(Bool,size), t: TrueIndex<size,row>) ->
    Index.At(size):
  match t:
    case TrueIndex{idx,ok}: idx

def true_index_same(-size: Nat, -row: Finite.Vec(Bool,size), +i: Index.At(size),
    +p1: {Finite.get(Bool,size,row,i) == True{} : Bool},
    +p2: {Finite.get(Bool,size,row,i) == True{} : Bool}) ->
    {TrueIndex{i,p1} == TrueIndex{i,p2} : TrueIndex<size,row>}:
  Equal.cong({Finite.get(Bool,size,row,i) == True{} : Bool},TrueIndex<size,row>,
    p => TrueIndex{i,p},p1,p2,
    BooleanPaths.true_unique(Finite.get(Bool,size,row,i),p1,p2))

def true_index_eq_at(-size: Nat, -row: Finite.Vec(Bool,size), +i: Index.At(size),
    +p1: {Finite.get(Bool,size,row,i) == True{} : Bool}, -j: Index.At(size),
    eq: {i == j : Index.At(size)}) ->
    @+p2: {Finite.get(Bool,size,row,j) == True{} : Bool} ->
    {TrueIndex{i,p1} == TrueIndex{j,p2} : TrueIndex<size,row>}:
  %eq : @+p2: {Finite.get(Bool,size,row,_) == True{} : Bool} ->
    {TrueIndex{i,p1} == TrueIndex{_,p2} : TrueIndex<size,row>}
  p2 => true_index_same(size,row,i,p1,p2)

def true_index_injective(-size: Nat, -row: Finite.Vec(Bool,size),
    +t1: TrueIndex<size,row>, +t2: TrueIndex<size,row>,
    same: {true_index_val(size,row,t1) == true_index_val(size,row,t2) : Index.At(size)}) ->
    {t1 == t2 : TrueIndex<size,row>}:
  match t1 t2:
    case TrueIndex{i1,p1} TrueIndex{i2,p2}:
      true_index_eq_at(size,row,i1,p1,i2,same)(p2)

def true_index_ambient_valid(-size: Nat, -row: Finite.Vec(Bool,size)) ->
    Ambient.Valid(TrueIndex<size,row>,Index.At(size),Fn.Code{true_index_val(size,row)}):
  (t => (true_index_val(size,row,t),{==}),
   t1 => t2 => same => true_index_injective(size,row,t1,t2,same))

type TruePair<-size: Nat, -grid: Finite.Vec(Finite.Vec(Bool,size),size)> is Data:
  TruePair{
    +fst: Index.At(size),
    +snd: Index.At(size),
    +ok: {Finite.get(Bool,size,Finite.get(Finite.Vec(Bool,size),size,grid,fst),snd) == True{} : Bool}
  }

def true_pair_val(-size: Nat, -grid: Finite.Vec(Finite.Vec(Bool,size),size),
    t: TruePair<size,grid>) -> Pair.LinkPair<Index.At(size),Index.At(size)>:
  match t:
    case TruePair{a,b,ok}: Pair.LinkPair{a,b}

def true_pair_same(-size: Nat, -grid: Finite.Vec(Finite.Vec(Bool,size),size),
    +a: Index.At(size), +b: Index.At(size),
    +p1: {Finite.get(Bool,size,Finite.get(Finite.Vec(Bool,size),size,grid,a),b) == True{} : Bool},
    +p2: {Finite.get(Bool,size,Finite.get(Finite.Vec(Bool,size),size,grid,a),b) == True{} : Bool}) ->
    {TruePair{a,b,p1} == TruePair{a,b,p2} : TruePair<size,grid>}:
  Equal.cong(
    {Finite.get(Bool,size,Finite.get(Finite.Vec(Bool,size),size,grid,a),b) == True{} : Bool},
    TruePair<size,grid>,
    p => TruePair{a,b,p},p1,p2,
    BooleanPaths.true_unique(
      Finite.get(Bool,size,Finite.get(Finite.Vec(Bool,size),size,grid,a),b),p1,p2))

def true_pair_eq_at(-size: Nat, -grid: Finite.Vec(Finite.Vec(Bool,size),size),
    +a1: Index.At(size), +b1: Index.At(size),
    +p1: {Finite.get(Bool,size,Finite.get(Finite.Vec(Bool,size),size,grid,a1),b1) == True{} : Bool},
    -a2: Index.At(size), -b2: Index.At(size),
    ea: {a1 == a2 : Index.At(size)}, eb: {b1 == b2 : Index.At(size)}) ->
    @+p2: {Finite.get(Bool,size,Finite.get(Finite.Vec(Bool,size),size,grid,a2),b2) == True{} : Bool} ->
    {TruePair{a1,b1,p1} == TruePair{a2,b2,p2} : TruePair<size,grid>}:
  %ea : @+p2: {Finite.get(Bool,size,Finite.get(Finite.Vec(Bool,size),size,grid,_),b2) == True{} : Bool} ->
    {TruePair{a1,b1,p1} == TruePair{_,b2,p2} : TruePair<size,grid>}
  %eb : @+p2: {Finite.get(Bool,size,Finite.get(Finite.Vec(Bool,size),size,grid,a1),_) == True{} : Bool} ->
    {TruePair{a1,b1,p1} == TruePair{a1,_,p2} : TruePair<size,grid>}
  p2 => true_pair_same(size,grid,a1,b1,p1,p2)

def pair_eq_split(-A: Data, -B: Data, -a1: A, -b1: B, -p2: Pair.LinkPair<A,B>,
    eq: {Pair.LinkPair{a1,b1} == p2 : Pair.LinkPair<A,B>}) ->
    Finite.Cell<{a1 == Pair.left(A,B,p2) : A},{b1 == Pair.right(A,B,p2) : B}>:
  %eq : Finite.Cell<{a1 == Pair.left(A,B,_) : A},{b1 == Pair.right(A,B,_) : B}>
  Finite.Cell{{==},{==}}

def true_pair_injective_use(-size: Nat, -grid: Finite.Vec(Finite.Vec(Bool,size),size),
    +a1: Index.At(size), +b1: Index.At(size),
    +p1: {Finite.get(Bool,size,Finite.get(Finite.Vec(Bool,size),size,grid,a1),b1) == True{} : Bool},
    -a2: Index.At(size), -b2: Index.At(size),
    +p2: {Finite.get(Bool,size,Finite.get(Finite.Vec(Bool,size),size,grid,a2),b2) == True{} : Bool},
    parts: Finite.Cell<{a1 == a2 : Index.At(size)},{b1 == b2 : Index.At(size)}>) ->
    {TruePair{a1,b1,p1} == TruePair{a2,b2,p2} : TruePair<size,grid>}:
  match parts:
    case Finite.Cell{ea,eb}:
      true_pair_eq_at(size,grid,a1,b1,p1,a2,b2,ea,eb)(p2)

def true_pair_injective(-size: Nat, -grid: Finite.Vec(Finite.Vec(Bool,size),size),
    +t1: TruePair<size,grid>, +t2: TruePair<size,grid>,
    same: {true_pair_val(size,grid,t1) == true_pair_val(size,grid,t2) :
      Pair.LinkPair<Index.At(size),Index.At(size)>}) ->
    {t1 == t2 : TruePair<size,grid>}:
  match t1 t2:
    case TruePair{a1,b1,p1} TruePair{a2,b2,p2}:
      true_pair_injective_use(size,grid,a1,b1,p1,a2,b2,p2,
        pair_eq_split(Index.At(size),Index.At(size),a1,b1,Pair.LinkPair{a2,b2},same))

def true_pair_ambient_valid(-size: Nat, -grid: Finite.Vec(Finite.Vec(Bool,size),size)) ->
    Ambient.Valid(TruePair<size,grid>,Pair.LinkPair<Index.At(size),Index.At(size)>,
      Fn.Code{true_pair_val(size,grid)}):
  (t => (true_pair_val(size,grid,t),{==}),
   t1 => t2 => same => true_pair_injective(size,grid,t1,t2,same))

def head_vertex(+size: Nat, +row: Finite.Vec(Bool,size)) -> Vertex.Code<Index.At(size)>:
  Vertex.Code{TrueIndex<size,row>,Fn.Code{true_index_val(size,row)}}

def pair_vertex(+size: Nat, +grid: Finite.Vec(Finite.Vec(Bool,size),size)) ->
    Vertex.Code<Pair.LinkPair<Index.At(size),Index.At(size)>>:
  Vertex.Code{TruePair<size,grid>,Fn.Code{true_pair_val(size,grid)}}

def head_vertex_valid(+size: Nat, +row: Finite.Vec(Bool,size)) ->
    Vertex.Valid(Index.At(size),head_vertex(size,row)):
  Vertex.valid(TrueIndex<size,row>,Index.At(size),
    Fn.Code{true_index_val(size,row)},true_index_ambient_valid(size,row))

def pair_vertex_valid(+size: Nat, +grid: Finite.Vec(Finite.Vec(Bool,size),size)) ->
    Vertex.Valid(Pair.LinkPair<Index.At(size),Index.At(size)>,pair_vertex(size,grid)):
  Vertex.valid(TruePair<size,grid>,Pair.LinkPair<Index.At(size),Index.At(size)>,
    Fn.Code{true_pair_val(size,grid)},true_pair_ambient_valid(size,grid))

def head_vertices(+n: Nat, +size: Nat, +rows: Finite.Vec(Finite.Vec(Bool,size),n)) ->
    Finite.Vec(Vertex.Code<Index.At(size)>,n):
  match n:
    case 0n: Unit{}
    case 1n+p:
      match rows:
        case Finite.Cell{r,rt}: Finite.Cell{head_vertex(size,r),head_vertices(p,size,rt)}

def get_head_vertices(+n: Nat, +size: Nat, +rows: Finite.Vec(Finite.Vec(Bool,size),n),
    +d: Index.At(n)) ->
    {Finite.get(Vertex.Code<Index.At(size)>,n,head_vertices(n,size,rows),d) ==
     head_vertex(size,Finite.get(Finite.Vec(Bool,size),n,rows,d)) :
     Vertex.Code<Index.At(size)>}:
  match n:
    case 0n:
      Index.absurd(
        {Finite.get(Vertex.Code<Index.At(size)>,0n,head_vertices(0n,size,rows),d) ==
         head_vertex(size,Finite.get(Finite.Vec(Bool,size),0n,rows,d)) :
         Vertex.Code<Index.At(size)>},d)
    case 1n+p:
      match rows:
        case Finite.Cell{r,rt}:
          match d:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{j}: get_head_vertices(p,size,rt,j)

def pair_vertices(+n: Nat, +size: Nat,
    +grids: Finite.Vec(Finite.Vec(Finite.Vec(Bool,size),size),n)) ->
    Finite.Vec(Vertex.Code<Pair.LinkPair<Index.At(size),Index.At(size)>>,n):
  match n:
    case 0n: Unit{}
    case 1n+p:
      match grids:
        case Finite.Cell{g,gt}: Finite.Cell{pair_vertex(size,g),pair_vertices(p,size,gt)}

def get_pair_vertices(+n: Nat, +size: Nat,
    +grids: Finite.Vec(Finite.Vec(Finite.Vec(Bool,size),size),n), +d: Index.At(n)) ->
    {Finite.get(Vertex.Code<Pair.LinkPair<Index.At(size),Index.At(size)>>,n,
       pair_vertices(n,size,grids),d) ==
     pair_vertex(size,Finite.get(Finite.Vec(Finite.Vec(Bool,size),size),n,grids,d)) :
     Vertex.Code<Pair.LinkPair<Index.At(size),Index.At(size)>>}:
  match n:
    case 0n:
      Index.absurd(
        {Finite.get(Vertex.Code<Pair.LinkPair<Index.At(size),Index.At(size)>>,0n,
           pair_vertices(0n,size,grids),d) ==
         pair_vertex(size,Finite.get(Finite.Vec(Finite.Vec(Bool,size),size),0n,grids,d)) :
         Vertex.Code<Pair.LinkPair<Index.At(size),Index.At(size)>>},d)
    case 1n+p:
      match grids:
        case Finite.Cell{g,gt}:
          match d:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{j}: get_pair_vertices(p,size,gt,j)

# [impl->req~clafer-finite-checker~1]
def realize(+n: Nat, +size: Nat, +c: Candidate<n,size>) ->
    Structural.Configuration<n,Index.At(size)>:
  Structural.Configuration{
    cand_root(n,size,c),
    head_vertices(n,size,cand_head(n,size,c)),
    pair_vertices(n,size,cand_contains(n,size,c)),
    pair_vertices(n,size,cand_deref(n,size,c))
  }

def head_at_realize(+n: Nat, +size: Nat, +c: Candidate<n,size>, +d: Index.At(n)) ->
    {Structural.head_at(n,Index.At(size),realize(n,size,c),d) ==
     head_vertex(size,head_row(n,size,c,d)) : Vertex.Code<Index.At(size)>}:
  get_head_vertices(n,size,cand_head(n,size,c),d)

def contains_at_realize(+n: Nat, +size: Nat, +c: Candidate<n,size>, +d: Index.At(n)) ->
    {Structural.contains_at(n,Index.At(size),realize(n,size,c),d) ==
     pair_vertex(size,contains_grid(n,size,c,d)) :
     Vertex.Code<Pair.LinkPair<Index.At(size),Index.At(size)>>}:
  get_pair_vertices(n,size,cand_contains(n,size,c),d)

def deref_at_realize(+n: Nat, +size: Nat, +c: Candidate<n,size>, +d: Index.At(n)) ->
    {Structural.deref_at(n,Index.At(size),realize(n,size,c),d) ==
     pair_vertex(size,deref_grid(n,size,c,d)) :
     Vertex.Code<Pair.LinkPair<Index.At(size),Index.At(size)>>}:
  get_pair_vertices(n,size,cand_deref(n,size,c),d)

# [proof->req~clafer-finite-checker~1]
def realize_admitted(+n: Nat, +size: Nat, +c: Candidate<n,size>) ->
    Structural.Admitted(n,Index.At(size),realize(n,size,c)):
  d =>
    Vertex.transport_valid(Index.At(size),
      head_vertex(size,head_row(n,size,c,d)),
      Structural.head_at(n,Index.At(size),realize(n,size,c),d),
      Equal.sym(Vertex.Code<Index.At(size)>,
        Structural.head_at(n,Index.At(size),realize(n,size,c),d),
        head_vertex(size,head_row(n,size,c,d)),
        head_at_realize(n,size,c,d)),
      head_vertex_valid(size,head_row(n,size,c,d)))

def realize_contains_valid(+n: Nat, +size: Nat, +c: Candidate<n,size>, +d: Index.At(n)) ->
    Vertex.Valid(Pair.LinkPair<Index.At(size),Index.At(size)>,
      Structural.contains_at(n,Index.At(size),realize(n,size,c),d)):
  Vertex.transport_valid(Pair.LinkPair<Index.At(size),Index.At(size)>,
    pair_vertex(size,contains_grid(n,size,c,d)),
    Structural.contains_at(n,Index.At(size),realize(n,size,c),d),
    Equal.sym(Vertex.Code<Pair.LinkPair<Index.At(size),Index.At(size)>>,
      Structural.contains_at(n,Index.At(size),realize(n,size,c),d),
      pair_vertex(size,contains_grid(n,size,c,d)),
      contains_at_realize(n,size,c,d)),
    pair_vertex_valid(size,contains_grid(n,size,c,d)))

def realize_deref_valid(+n: Nat, +size: Nat, +c: Candidate<n,size>, +d: Index.At(n)) ->
    Vertex.Valid(Pair.LinkPair<Index.At(size),Index.At(size)>,
      Structural.deref_at(n,Index.At(size),realize(n,size,c),d)):
  Vertex.transport_valid(Pair.LinkPair<Index.At(size),Index.At(size)>,
    pair_vertex(size,deref_grid(n,size,c,d)),
    Structural.deref_at(n,Index.At(size),realize(n,size,c),d),
    Equal.sym(Vertex.Code<Pair.LinkPair<Index.At(size),Index.At(size)>>,
      Structural.deref_at(n,Index.At(size),realize(n,size,c),d),
      pair_vertex(size,deref_grid(n,size,c,d)),
      deref_at_realize(n,size,c,d)),
    pair_vertex_valid(size,deref_grid(n,size,c,d)))

def with_true_index_box(-size: Nat, -row: Finite.Vec(Bool,size),
    -C: Vertex.Box<TrueIndex<size,row>> -> Type,
    box: Vertex.Box<TrueIndex<size,row>>,
    k: @+idx: Index.At(size) ->
       @+ok: {Finite.get(Bool,size,row,idx) == True{} : Bool} ->
       C(Vertex.Box{TrueIndex{idx,ok}})) -> C(box):
  match box:
    case Vertex.Box{TrueIndex{idx,ok}}: k(idx,ok)

def with_true_pair_box(-size: Nat, -grid: Finite.Vec(Finite.Vec(Bool,size),size),
    -C: Vertex.Box<TruePair<size,grid>> -> Type,
    box: Vertex.Box<TruePair<size,grid>>,
    k: @+a: Index.At(size) -> @+b: Index.At(size) ->
       @+ok: {Finite.get(Bool,size,Finite.get(Finite.Vec(Bool,size),size,grid,a),b) == True{} : Bool} ->
       C(Vertex.Box{TruePair{a,b,ok}})) -> C(box):
  match box:
    case Vertex.Box{TruePair{a,b,ok}}: k(a,b,ok)

def head_member_to_bit_step(+size: Nat, +row: Finite.Vec(Bool,size),
    -idx: Index.At(size), -x: Index.At(size),
    ok: {Finite.get(Bool,size,row,idx) == True{} : Bool},
    owned: {idx == x : Index.At(size)}) ->
    {Finite.get(Bool,size,row,x) == True{} : Bool}:
  %owned : {Finite.get(Bool,size,row,_) == True{} : Bool}
  ok

# Constructive membership <-> bit-equality equivalences.
def head_member_to_bit(+size: Nat, +row: Finite.Vec(Bool,size), +x: Index.At(size),
    mem: Structural.Member<Index.At(size),head_vertex(size,row),x>) ->
    {Finite.get(Bool,size,row,x) == True{} : Bool}:
  Structural.with_member(Index.At(size),head_vertex(size,row),x,
    {Finite.get(Bool,size,row,x) == True{} : Bool},mem,
    box => owned =>
      with_true_index_box(size,row,
        b => Ambient.Equal(Vertex.Carrier(Index.At(size),head_vertex(size,row)),
          Index.At(size),Index.At(size),
          Vertex.embedding(Index.At(size),head_vertex(size,row)),
          Fn.identity(Index.At(size)),b,x) ->
          {Finite.get(Bool,size,row,x) == True{} : Bool},
        box,
        idx => ok => owned2 =>
          head_member_to_bit_step(size,row,idx,x,ok,owned2))(owned))

def head_member_of_bit(+size: Nat, +row: Finite.Vec(Bool,size), +x: Index.At(size),
    h: {Finite.get(Bool,size,row,x) == True{} : Bool}) ->
    Structural.Member<Index.At(size),head_vertex(size,row),x>:
  Structural.Member{Vertex.Box{TrueIndex{x,h}},{==}}

def pair_member_to_bit_use(+size: Nat, +grid: Finite.Vec(Finite.Vec(Bool,size),size),
    -a0: Index.At(size), -b0: Index.At(size),
    -a: Index.At(size), -b: Index.At(size),
    ok: {Finite.get(Bool,size,Finite.get(Finite.Vec(Bool,size),size,grid,a0),b0) == True{} : Bool},
    parts: Finite.Cell<{a0 == a : Index.At(size)},{b0 == b : Index.At(size)}>) ->
    {Finite.get(Bool,size,Finite.get(Finite.Vec(Bool,size),size,grid,a),b) == True{} : Bool}:
  match parts:
    case Finite.Cell{ea,eb}:
      %ea : {Finite.get(Bool,size,Finite.get(Finite.Vec(Bool,size),size,grid,_),b) == True{} : Bool}
      %eb : {Finite.get(Bool,size,Finite.get(Finite.Vec(Bool,size),size,grid,a0),_) == True{} : Bool}
      ok

def pair_member_to_bit(+size: Nat, +grid: Finite.Vec(Finite.Vec(Bool,size),size),
    +a: Index.At(size), +b: Index.At(size),
    mem: Structural.Member<Pair.LinkPair<Index.At(size),Index.At(size)>,
      pair_vertex(size,grid),Pair.LinkPair{a,b}>) ->
    {Finite.get(Bool,size,Finite.get(Finite.Vec(Bool,size),size,grid,a),b) == True{} : Bool}:
  Structural.with_member(Pair.LinkPair<Index.At(size),Index.At(size)>,
    pair_vertex(size,grid),Pair.LinkPair{a,b},
    {Finite.get(Bool,size,Finite.get(Finite.Vec(Bool,size),size,grid,a),b) == True{} : Bool},mem,
    box => owned =>
      with_true_pair_box(size,grid,
        bx => Ambient.Equal(
          Vertex.Carrier(Pair.LinkPair<Index.At(size),Index.At(size)>,pair_vertex(size,grid)),
          Pair.LinkPair<Index.At(size),Index.At(size)>,Pair.LinkPair<Index.At(size),Index.At(size)>,
          Vertex.embedding(Pair.LinkPair<Index.At(size),Index.At(size)>,pair_vertex(size,grid)),
          Fn.identity(Pair.LinkPair<Index.At(size),Index.At(size)>),bx,Pair.LinkPair{a,b}) ->
          {Finite.get(Bool,size,Finite.get(Finite.Vec(Bool,size),size,grid,a),b) == True{} : Bool},
        box,
        a0 => b0 => ok => owned2 =>
          pair_member_to_bit_use(size,grid,a0,b0,a,b,ok,
            pair_eq_split(Index.At(size),Index.At(size),a0,b0,Pair.LinkPair{a,b},owned2)))(owned))

def pair_member_of_bit(+size: Nat, +grid: Finite.Vec(Finite.Vec(Bool,size),size),
    +a: Index.At(size), +b: Index.At(size),
    h: {Finite.get(Bool,size,Finite.get(Finite.Vec(Bool,size),size,grid,a),b) == True{} : Bool}) ->
    Structural.Member<Pair.LinkPair<Index.At(size),Index.At(size)>,
      pair_vertex(size,grid),Pair.LinkPair{a,b}>:
  Structural.Member{Vertex.Box{TruePair{a,b,h}},{==}}

# [proof->req~clafer-finite-checker~1]
def in_head_to(+n: Nat, +size: Nat, +c: Candidate<n,size>,
    +d: Index.At(n), +x: Index.At(size),
    mem: Structural.InHead(n,Index.At(size),realize(n,size,c),d,x)) ->
    {head_bit(n,size,c,d,x) == True{} : Bool}:
  head_member_to_bit(size,head_row(n,size,c,d),x,
    Structural.member_cast_vertex(Index.At(size),
      Structural.head_at(n,Index.At(size),realize(n,size,c),d),
      head_vertex(size,head_row(n,size,c,d)),
      x,head_at_realize(n,size,c,d),mem))

# [proof->req~clafer-finite-checker~1]
def in_head_of(+n: Nat, +size: Nat, +c: Candidate<n,size>,
    +d: Index.At(n), +x: Index.At(size),
    h: {head_bit(n,size,c,d,x) == True{} : Bool}) ->
    Structural.InHead(n,Index.At(size),realize(n,size,c),d,x):
  Structural.member_cast_vertex(Index.At(size),
    head_vertex(size,head_row(n,size,c,d)),
    Structural.head_at(n,Index.At(size),realize(n,size,c),d),
    x,
    Equal.sym(Vertex.Code<Index.At(size)>,
      Structural.head_at(n,Index.At(size),realize(n,size,c),d),
      head_vertex(size,head_row(n,size,c,d)),
      head_at_realize(n,size,c,d)),
    head_member_of_bit(size,head_row(n,size,c,d),x,h))

# [proof->req~clafer-finite-checker~1]
def in_contains_to(+n: Nat, +size: Nat, +c: Candidate<n,size>,
    +d: Index.At(n), +p: Index.At(size), +x: Index.At(size),
    mem: Structural.InContains(n,Index.At(size),realize(n,size,c),d,p,x)) ->
    {contains_bit(n,size,c,d,p,x) == True{} : Bool}:
  pair_member_to_bit(size,contains_grid(n,size,c,d),p,x,
    Structural.member_cast_vertex(Pair.LinkPair<Index.At(size),Index.At(size)>,
      Structural.contains_at(n,Index.At(size),realize(n,size,c),d),
      pair_vertex(size,contains_grid(n,size,c,d)),
      Pair.LinkPair{p,x},contains_at_realize(n,size,c,d),mem))

# [proof->req~clafer-finite-checker~1]
def in_contains_of(+n: Nat, +size: Nat, +c: Candidate<n,size>,
    +d: Index.At(n), +p: Index.At(size), +x: Index.At(size),
    h: {contains_bit(n,size,c,d,p,x) == True{} : Bool}) ->
    Structural.InContains(n,Index.At(size),realize(n,size,c),d,p,x):
  Structural.member_cast_vertex(Pair.LinkPair<Index.At(size),Index.At(size)>,
    pair_vertex(size,contains_grid(n,size,c,d)),
    Structural.contains_at(n,Index.At(size),realize(n,size,c),d),
    Pair.LinkPair{p,x},
    Equal.sym(Vertex.Code<Pair.LinkPair<Index.At(size),Index.At(size)>>,
      Structural.contains_at(n,Index.At(size),realize(n,size,c),d),
      pair_vertex(size,contains_grid(n,size,c,d)),
      contains_at_realize(n,size,c,d)),
    pair_member_of_bit(size,contains_grid(n,size,c,d),p,x,h))

# [proof->req~clafer-finite-checker~1]
def in_deref_to(+n: Nat, +size: Nat, +c: Candidate<n,size>,
    +d: Index.At(n), +x: Index.At(size), +t: Index.At(size),
    mem: Structural.InDeref(n,Index.At(size),realize(n,size,c),d,x,t)) ->
    {deref_bit(n,size,c,d,x,t) == True{} : Bool}:
  pair_member_to_bit(size,deref_grid(n,size,c,d),x,t,
    Structural.member_cast_vertex(Pair.LinkPair<Index.At(size),Index.At(size)>,
      Structural.deref_at(n,Index.At(size),realize(n,size,c),d),
      pair_vertex(size,deref_grid(n,size,c,d)),
      Pair.LinkPair{x,t},deref_at_realize(n,size,c,d),mem))

# [proof->req~clafer-finite-checker~1]
def in_deref_of(+n: Nat, +size: Nat, +c: Candidate<n,size>,
    +d: Index.At(n), +x: Index.At(size), +t: Index.At(size),
    h: {deref_bit(n,size,c,d,x,t) == True{} : Bool}) ->
    Structural.InDeref(n,Index.At(size),realize(n,size,c),d,x,t):
  Structural.member_cast_vertex(Pair.LinkPair<Index.At(size),Index.At(size)>,
    pair_vertex(size,deref_grid(n,size,c,d)),
    Structural.deref_at(n,Index.At(size),realize(n,size,c),d),
    Pair.LinkPair{x,t},
    Equal.sym(Vertex.Code<Pair.LinkPair<Index.At(size),Index.At(size)>>,
      Structural.deref_at(n,Index.At(size),realize(n,size,c),d),
      pair_vertex(size,deref_grid(n,size,c,d)),
      deref_at_realize(n,size,c,d)),
    pair_member_of_bit(size,deref_grid(n,size,c,d),x,t,h))
