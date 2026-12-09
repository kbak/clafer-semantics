import Base
import ../canonical_restrictions/Fixture.bend as Syntax
import ../canonical_model/FixtureSource.bend as Source
import ../canonical_model/FixtureResources.bend as Resources
import ../canonical_reflection/KeyFixture.bend as Prior
import ../realization/Bank.bend as Bank
import ../vocabulary/Formula.bend as Formula
import ../vocabulary/FormulaEquality.bend as Equality
import ../structure/Raw.bend as Raw
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram

# Effective membership retains full formula identity, including isolated
# vertices. This is a source bank, not a decoder input.
type Member<-F: Data,-decode: F -> Formula.Code<Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge>,
    -query: Formula.Code<Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge>> is Type:
  Member{+index: F,+value: Formula.Code<Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge>,
    +at: {value == decode(index) : Formula.Code<Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge>},
    same: Formula.Same(Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,value,query)}

def member(-F: Data,-decode: F -> Formula.Code<Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge>,p: Syntax.Symbol,b: Graph.Code<Syntax.vertices(p),Syntax.edges(p),Bool,Syntax.Edge>) -> Type:
  Member<F,decode,Formula.Formula{p,b}>

def transport(-F: Data,-decode: F -> Formula.Code<Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge>,
    +first: Formula.Code<Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge>,+second: Formula.Code<Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge>,
    same: Formula.Same(Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,first,second),proof: Member<F,decode,first>) -> Member<F,decode,second>:
  match proof:
    case Member{index,value,at,previous}:
      Member{index,value,at,Equality.trans(Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,value,first,second,previous,same)}

# [proof->req~formalcd-declarations~1]
def respects(-F: Data,-decode: F -> Formula.Code<Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge>) -> Diagram.Extensional(Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,member(F,decode)):
  p => b => c => same => proof => transport(F,decode,Formula.Formula{p,b},Formula.Formula{p,c},({==},same),proof)

def observed(-F: Data,-decode: F -> Formula.Code<Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge>,+query: Formula.Code<Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge>,
    +index: F,+value: Formula.Code<Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge>,
    +at: {value == decode(index) : Formula.Code<Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge>},same: Formula.Same(Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,value,query)) ->
    &f: F -> Formula.Same(Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,decode(f),query):
  (index,%at : Formula.Same(Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,_,query)
    same)

def covers(-F: Data,-decode: F -> Formula.Code<Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge>,+query: Formula.Code<Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge>,
    valid: Formula.Valid(Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.arity,Bool,Syntax.Edge,Syntax.shape(),query),
    proof: member(F,decode,Formula.symbol(Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,query),Formula.binding(Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,query))) ->
    &f: F -> Formula.Same(Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,decode(f),query):
  match query:
    case Formula.Formula{p,b}:
      match proof:
        case Member{index,value,at,same}: observed(F,decode,query,index,value,at,same)

# [impl->req~formalcd-declarations~1]
def raw(-F: Data,-decode: F -> Formula.Code<Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge>) -> Raw.Raw<Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Empty>:
  Raw.Raw{Diagram.Object{Syntax.shape(),Syntax.endpoint_live(),member(F,decode),respects(F,decode)},Source.metadata()}

def empty_registered(+f: Empty) -> (Formula.Valid(Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.arity,Bool,Syntax.Edge,Syntax.shape(),Syntax.empty_decode(f)) & member(Empty,Syntax.empty_decode,Formula.symbol(Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.empty_decode(f)),Formula.binding(Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.empty_decode(f)))):
  match f:

def empty_unique(+f: Empty,+g: Empty,same: Formula.Same(Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.empty_decode(f),Syntax.empty_decode(g))) -> {f == g : Empty}:
  match f:

# [proof->req~formalcd-declarations~1]
def empty_exact() -> Bank.Exact<Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.arity,Bool,Syntax.Edge,Syntax.shape(),Syntax.empty_decode,member(Empty,Syntax.empty_decode)>:
  Bank.Exact{Resources.empty_formulas(),empty_registered,covers(Empty,Syntax.empty_decode),empty_unique}

def repeated_registered(+f: Unit) -> (Formula.Valid(Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.arity,Bool,Syntax.Edge,Syntax.shape(),Syntax.positive_decode(f)) & member(Unit,Syntax.positive_decode,Formula.symbol(Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.positive_decode(f)),Formula.binding(Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.positive_decode(f)))):
  (Syntax.full_valid(True{}),Member{f,Syntax.positive_decode(f),{==},Formula.refl(Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.positive_decode(f))})

# [proof->req~formalcd-declarations~1]
def repeated_exact() -> Bank.Exact<Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.arity,Bool,Syntax.Edge,Syntax.shape(),Syntax.positive_decode,member(Unit,Syntax.positive_decode)>:
  Bank.Exact{Resources.repeated_formulas(),repeated_registered,covers(Unit,Syntax.positive_decode),f => g => same => Prior.unit_same(f,g)}

def zero_registered(+f: Unit) -> (Formula.Valid(Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.arity,Bool,Syntax.Edge,Syntax.shape(),Syntax.zero_decode(f)) & member(Unit,Syntax.zero_decode,Formula.symbol(Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.zero_decode(f)),Formula.binding(Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.zero_decode(f)))):
  (Syntax.zero_valid(),Member{f,Syntax.zero_decode(f),{==},Formula.refl(Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.zero_decode(f))})

# [proof->req~formalcd-declarations~1]
def zero_exact() -> Bank.Exact<Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.arity,Bool,Syntax.Edge,Syntax.shape(),Syntax.zero_decode,member(Unit,Syntax.zero_decode)>:
  Bank.Exact{Resources.zero_formulas(),zero_registered,covers(Unit,Syntax.zero_decode),f => g => same => Prior.unit_same(f,g)}

def collision_registered(+f: Bool) -> (Formula.Valid(Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.arity,Bool,Syntax.Edge,Syntax.shape(),Syntax.collision_decode(f)) & member(Bool,Syntax.collision_decode,Formula.symbol(Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.collision_decode(f)),Formula.binding(Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.collision_decode(f)))):
  (Syntax.full_valid(f),Member{f,Syntax.collision_decode(f),{==},Formula.refl(Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.collision_decode(f))})

# [proof->req~formalcd-declarations~1]
def collision_exact() -> Bank.Exact<Bool,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.arity,Bool,Syntax.Edge,Syntax.shape(),Syntax.collision_decode,member(Bool,Syntax.collision_decode)>:
  Bank.Exact{Resources.collision_formulas(),collision_registered,covers(Bool,Syntax.collision_decode),Syntax.full_injective}
