import Base
import ./Bank.bend as Bank
import ./Arguments.bend as Arguments
import ./Conditions.bend as Conditions
import ./Fiber.bend as Fiber
import ../vocabulary/Formula.bend as Formula
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/family/Dependent.bend as Dependent
import ../../DPGraph/family/Family.bend as Family
import ../../DPGraph/isomorphism/Fixture.bend as IsoFixture
import ../../DPGraph/support/Fixture.bend as Support
import ../../DPGraph/semantic/Fixture.bend as Logic

def Vertices(p: Unit) -> Data:
  Unit

def Edges(p: Unit) -> Data:
  Bool

def arity(p: Unit) -> Graph.Shape<Unit,Bool>:
  Graph.Shape{Fn.Code{x => Unit{}},Fn.Code{x => Unit{}}}

def shape() -> Graph.Shape<Unit,Unit>:
  Graph.Shape{Fn.identity(Unit),Fn.identity(Unit)}

def decode(f: Unit) -> Formula.Code<Unit,Vertices,Edges,Unit,Unit>:
  Formula.Formula{Unit{},Graph.Code{Fn.Code{x => Unit{}},Fn.Code{x => Unit{}}}}

def member(p: Unit, b: Graph.Code<Unit,Bool,Unit,Unit>) -> Type:
  Formula.Same(Unit,Vertices,Edges,Unit,Unit,decode(Unit{}),Formula.Formula{p,b})

def admitted(+f: Unit) -> Formula.Valid(Unit,Vertices,Edges,arity,Unit,Unit,shape(),decode(f)):
  (u => (Unit{},{==}),i => (Unit{},({==},({==},{==}))))

def registered(+f: Unit) -> Formula.Valid(Unit,Vertices,Edges,arity,Unit,Unit,shape(),decode(f)) &
    member(Unit{},Formula.binding(Unit,Vertices,Edges,Unit,Unit,decode(f))):
  (admitted(f),Formula.refl(Unit,Vertices,Edges,Unit,Unit,decode(f)))

def covers(+c: Formula.Code<Unit,Vertices,Edges,Unit,Unit>, valid: Formula.Valid(Unit,Vertices,Edges,arity,Unit,Unit,shape(),c),
           mem: member(Formula.symbol(Unit,Vertices,Edges,Unit,Unit,c),Formula.binding(Unit,Vertices,Edges,Unit,Unit,c))) ->
    &f: Unit -> Formula.Same(Unit,Vertices,Edges,Unit,Unit,decode(f),c):
  match c:
    case Formula.Formula{p,b}: (Unit{},mem)

# [proof->req~formalcd-metamodel-realization~1]
def bank() -> Bank.Exact<Unit,Unit,Vertices,Edges,arity,Unit,Unit,shape(),decode,member>:
  Bank.Exact{f => (decode(f),{==}),registered,covers,x => y => same => Support.unit_equal(x,y)}

def evaluate(f: Unit, i: Bool) -> Unit:
  Unit{}

# [proof->req~formalcd-metamodel-realization~1]
def arguments() -> Arguments.Exact<Unit,Unit,Vertices,Edges,Unit,Unit,decode,evaluate>:
  Arguments.Exact{f => i => (Unit{},{==}),f => i => {==}}

def indices(f: Unit) -> Data:
  Bool

def code() -> Dependent.Code<Unit,Unit,indices>:
  Arguments.code(Unit,Unit,Vertices,Edges,Unit,Unit,decode,evaluate)

def link(+i: Bool) -> Family.Fiber<Unit,Unit,Dependent.Head<Unit,indices>,Dependent.sum(Unit,Unit,indices,code()),Unit{}>:
  Dependent.member(Unit,Unit,indices,code(),Unit{},i)

def position(h: Dependent.Head<Unit,indices>) -> Bool:
  match h:
    case Dependent.Head{f,i}: i

# [proof->req~formalcd-metamodel-realization~1]
def repeated_distinct(same: Family.SameIndex(Unit,Unit,Dependent.Head<Unit,indices>,Dependent.sum(Unit,Unit,indices,code()),Unit{},link(False{}),link(True{}))) -> Empty:
  Logic.false_true(Equal.cong(Dependent.Head<Unit,indices>,Bool,position,Dependent.Head{Unit{},False{}},Dependent.Head{Unit{},True{}},same))

# [proof->req~span-family-correspondence~1]
def recovered(+i: Bool) -> {Fiber.to_index(Unit,Unit,indices,code(),Unit{},link(i)) == i : Bool}:
  Fiber.index_roundtrip(Unit,Unit,indices,code(),Unit{},i)

# [proof->req~predicate-key~1]
def reorder() -> Conditions.SameArguments(Unit,Vertices,Edges,Unit,Unit,decode(Unit{}),decode(Unit{})):
  IsoFixture.swap()

# [proof->req~formalcd-realization-boundaries~1]
def supported() -> Conditions.Supported(Unit,Unit,Vertices,Edges,Unit,Unit,decode):
  f => (False{},Unit{})

# [proof->req~formalcd-realization-boundaries~1]
def separated() -> Conditions.Separated(Unit,Unit,Vertices,Edges,Unit,Unit,decode):
  x => y => sym => args => Support.unit_equal(x,y)

def links() -> List<&2,Dependent.Head<Unit,indices>>:
  [Family.index(Unit,Unit,Dependent.Head<Unit,indices>,Dependent.sum(Unit,Unit,indices,code()),Unit{},link(False{})),
   Family.index(Unit,Unit,Dependent.Head<Unit,indices>,Dependent.sum(Unit,Unit,indices,code()),Unit{},link(True{}))]

def count(xs: List<&2,Dependent.Head<Unit,indices>>) -> Nat:
  match xs:
    case []: 0n
    case x <> rest: 1n+count(rest)

# [proof->req~formalcd-metamodel-realization~1]
def count_exact() -> {count(links()) == 2n : Nat}:
  {==}
