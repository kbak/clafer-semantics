import Base
import ./Bank.bend as Bank
import ./Arguments.bend as Arguments
import ./Conditions.bend as Conditions
import ./Fiber.bend as Fiber
import ./Candidate.bend as Candidate
import ../../DPGraph/isomorphism/Iso.bend as Iso
import ../binding/Fixture.bend as Old
import ../vocabulary/Formula.bend as Formula
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/family/Dependent.bend as Dependent
import ../../DPGraph/family/Family.bend as Family
import ../../DPGraph/semantic/Fixture.bend as Logic

# An infinite effective bank: one full isolated-vertex formula per natural.
def decode(n: Nat) -> Formula.Code<Unit,Old.Centers,Old.NoEdges,Nat,Empty>:
  Candidate.decode(n)

type Member<-p: Unit, -b: Graph.Code<Unit,Empty,Nat,Empty>> is Type:
  Member{+value: Nat, same: Formula.Same(Unit,Old.Centers,Old.NoEdges,Nat,Empty,decode(value),Formula.Formula{p,b})}

def member(p: Unit, b: Graph.Code<Unit,Empty,Nat,Empty>) -> Type:
  Member<p,b>

def registered(+n: Nat) ->
    Formula.Valid(Unit,Old.Centers,Old.NoEdges,Old.center_arity,Nat,Empty,Old.no_edges(),decode(n)) &
    member(Unit{},Formula.binding(Unit,Old.Centers,Old.NoEdges,Nat,Empty,decode(n))):
  (Old.isolated_valid(Candidate.center(n)),Member{n,Formula.refl(Unit,Old.Centers,Old.NoEdges,Nat,Empty,decode(n))})

def covers(+c: Formula.Code<Unit,Old.Centers,Old.NoEdges,Nat,Empty>,
           valid: Formula.Valid(Unit,Old.Centers,Old.NoEdges,Old.center_arity,Nat,Empty,Old.no_edges(),c),
           mem: member(Formula.symbol(Unit,Old.Centers,Old.NoEdges,Nat,Empty,c),Formula.binding(Unit,Old.Centers,Old.NoEdges,Nat,Empty,c))) ->
    &n: Nat -> Formula.Same(Unit,Old.Centers,Old.NoEdges,Nat,Empty,decode(n),c):
  match c:
    case Formula.Formula{p,b}:
      match mem:
        case Member{n,same}: (n,same)

def maps_identity(-a: Nat, -b: Nat,
    same: Graph.Same(Unit,Empty,Nat,Empty,Graph.Code{Fn.Code{u => a},Fn.identity(Empty)},Graph.Code{Fn.Code{u => b},Fn.identity(Empty)})) -> {a == b : Nat}:
  match same:
    case (vertices,edges): vertices(Unit{})

# [proof->req~formalcd-formula-identity~1]
def canonical_identity(+a: Nat, +b: Nat, same: Formula.Same(Unit,Old.Centers,Old.NoEdges,Nat,Empty,decode(a),decode(b))) -> {a == b : Nat}:
  match same:
    case (path,maps):
      +path: {Unit{} == Unit{} : Unit} = path
      maps_identity(a,b,Graph.trans(Unit,Empty,Nat,Empty,
        Graph.Code{Fn.Code{u => a},Fn.identity(Empty)},
        Formula.cast(Unit,Old.Centers,Old.NoEdges,Nat,Empty,Unit{},Unit{},path,Graph.Code{Fn.Code{u => a},Fn.identity(Empty)}),
        Graph.Code{Fn.Code{u => b},Fn.identity(Empty)},
        Graph.sym(Unit,Empty,Nat,Empty,
          Formula.cast(Unit,Old.Centers,Old.NoEdges,Nat,Empty,Unit{},Unit{},path,Graph.Code{Fn.Code{u => a},Fn.identity(Empty)}),
          Graph.Code{Fn.Code{u => a},Fn.identity(Empty)},Old.isolated_cast(Unit{},Unit{},path,Graph.Code{Fn.Code{u => a},Fn.identity(Empty)})),maps))

# [proof->req~formalcd-metamodel-realization~1]
def infinite_bank() -> Bank.Exact<Nat,Unit,Old.Centers,Old.NoEdges,Old.center_arity,Nat,Empty,Old.no_edges(),decode,member>:
  Bank.Exact{n => (decode(n),{==}),registered,covers,canonical_identity}

# [proof->req~formalcd-formula-identity~1]
def isolated_distinct(same: Formula.Same(Unit,Old.Centers,Old.NoEdges,Nat,Empty,decode(0n),decode(1n))) -> Empty:
  Old.changed_isolated(same)

def impossible_index(result: &i: Empty -> Unit) -> Empty:
  match result:
    case (i,u): i

# [proof->req~formalcd-realization-boundaries~1]
def unsupported(proof: Conditions.Supported(Nat,Unit,Old.Centers,Old.NoEdges,Nat,Empty,decode)) -> Empty:
  impossible_index(proof(0n))

def absent(n: Nat, i: Empty) -> Empty:
  i

# [proof->req~formalcd-metamodel-realization~1]
def zero_arguments() -> Arguments.Exact<Nat,Unit,Old.Centers,Old.NoEdges,Nat,Empty,decode,absent>:
  Arguments.Exact{n => i => Logic.absurd((&e: Empty -> {e == absent(n,i) : Empty}),i),
    n => i => Logic.absurd(Fn.At(Empty,Empty,Fn.identity(Empty),i,absent(n,i)),i)}

# Empty effective banks need no chosen formula or nonempty arity.
def empty_decode(x: Empty) -> Formula.Code<Unit,Old.Centers,Old.NoEdges,Nat,Empty>:
  match x:

def empty_member(p: Unit, b: Graph.Code<Unit,Empty,Nat,Empty>) -> Type:
  Empty

def empty_live(+x: Empty) -> &c: Formula.Code<Unit,Old.Centers,Old.NoEdges,Nat,Empty> -> {c == empty_decode(x) : Formula.Code<Unit,Old.Centers,Old.NoEdges,Nat,Empty>}:
  match x:

def empty_registered(+x: Empty) ->
    Formula.Valid(Unit,Old.Centers,Old.NoEdges,Old.center_arity,Nat,Empty,Old.no_edges(),empty_decode(x)) &
    empty_member(Formula.symbol(Unit,Old.Centers,Old.NoEdges,Nat,Empty,empty_decode(x)),Formula.binding(Unit,Old.Centers,Old.NoEdges,Nat,Empty,empty_decode(x))):
  match x:

def empty_covers(+c: Formula.Code<Unit,Old.Centers,Old.NoEdges,Nat,Empty>,
                 valid: Formula.Valid(Unit,Old.Centers,Old.NoEdges,Old.center_arity,Nat,Empty,Old.no_edges(),c),
                 mem: empty_member(Formula.symbol(Unit,Old.Centers,Old.NoEdges,Nat,Empty,c),Formula.binding(Unit,Old.Centers,Old.NoEdges,Nat,Empty,c))) ->
    &x: Empty -> Formula.Same(Unit,Old.Centers,Old.NoEdges,Nat,Empty,empty_decode(x),c):
  match mem:

def empty_unique(+x: Empty, +y: Empty, same: Formula.Same(Unit,Old.Centers,Old.NoEdges,Nat,Empty,empty_decode(x),empty_decode(y))) -> {x == y : Empty}:
  match x:

# [proof->req~formalcd-metamodel-realization~1]
def empty_bank() -> Bank.Exact<Empty,Unit,Old.Centers,Old.NoEdges,Old.center_arity,Nat,Empty,Old.no_edges(),empty_decode,empty_member>:
  Bank.Exact{empty_live,empty_registered,empty_covers,empty_unique}

def empty_support(+x: Empty) -> &i: Empty -> Unit:
  match x:

# [proof->req~formalcd-realization-boundaries~1]
def empty_supported() -> Conditions.Supported(Empty,Unit,Old.Centers,Old.NoEdges,Nat,Empty,empty_decode):
  empty_support

# Equal empty argument bags do not erase the isolated vertex assignment.
# [proof->req~predicate-key~1]
def same_empty_bags(+a: Nat, +b: Nat) -> Conditions.SameArguments(Unit,Old.Centers,Old.NoEdges,Nat,Empty,decode(a),decode(b)):
  Iso.refl(Unit,Empty,Empty,Empty,Conditions.arrows(Unit,Old.Centers,Old.NoEdges,Nat,Empty,decode(a)),Fn.identity(Empty))

# [proof->req~formalcd-realization-boundaries~1]
def not_separated(proof: Conditions.Separated(Nat,Unit,Old.Centers,Old.NoEdges,Nat,Empty,decode)) -> Empty:
  Logic.false_true(Equal.cong(Nat,Bool,Old.positive,0n,1n,proof(0n,1n,{==},same_empty_bags(0n,1n))))
