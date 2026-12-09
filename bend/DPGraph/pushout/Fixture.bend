import Base
import ../semantic/Fixture.bend as Logic
import ../semantic/Function.bend as Fn
import ../semantic/Graph.bend as Graph
import ../semantic/Diagram.bend as Diagram
import ../restriction/Model.bend as Model
import ./Bank.bend as Bank
import ./Union.bend as Union
import ./Cocone.bend as Cocone
import ./Models.bend as Models
import ./Candidate.bend as Candidate

def Vertices(p: Unit) -> Data:
  Bool

def Edges(p: Unit) -> Data:
  Unit

def Indices(p: Unit) -> Data:
  Unit

def Nats(p: Unit) -> Data:
  Nat

def shape() -> Graph.Shape<Bool,Unit>:
  Graph.Shape{Fn.Code{x => False{}},Fn.Code{x => False{}}}

def arity(p: Unit) -> Graph.Shape<Bool,Unit>:
  shape()

def endpoints() -> Graph.ShapeValid(Bool,Unit,shape()):
  (x => (False{},{==}),x => (False{},{==}))

def signature() -> Diagram.Signature<Unit,Vertices,Edges,arity>:
  Diagram.Signature{p => (shape(),({==},endpoints()))}

def vertex(+isolated: Bool, x: Bool) -> Bool:
  match x:
    case False{}:
      False{}
    case True{}:
      isolated

def binding(+isolated: Bool) -> Graph.Code<Bool,Unit,Bool,Unit>:
  Graph.Code{Fn.Code{x => vertex(isolated,x)},Fn.identity(Unit)}

def binding_valid(+isolated: Bool) -> Graph.Valid(Bool,Unit,Bool,Unit,shape(),shape(),binding(isolated)):
  (x => (vertex(isolated,x),{==}),x => (x,({==},({==},{==}))))

def left() -> Bank.Code<Unit,Vertices,Edges,Bool,Unit,Indices>:
  Bank.Code{p => i => x => vertex(False{},x),p => i => e => e}

def right() -> Bank.Code<Unit,Vertices,Edges,Bool,Unit,Indices>:
  Bank.Code{p => i => x => vertex(True{},x),p => i => e => e}

def left_valid() -> Bank.Valid(Unit,Vertices,Edges,arity,Bool,Unit,Indices,shape(),left()):
  p => i => binding_valid(False{})

def right_valid() -> Bank.Valid(Unit,Vertices,Edges,arity,Bool,Unit,Indices,shape(),right()):
  p => i => binding_valid(True{})

def identity() -> Graph.Code<Bool,Unit,Bool,Unit>:
  Graph.identity(Bool,Unit)

def Member(p: Unit, b: Graph.Code<Bool,Unit,Bool,Unit>) -> Type:
  Union.Member(Unit,Vertices,Edges,Bool,Unit,Bool,Unit,Bool,Unit,Indices,Indices,left(),right(),identity(),identity(),p,b)

# [proof->req~dpgraph-pushout-data~1]
def declared_left() -> Diagram.Declared(Unit,Vertices,Edges,arity,Bool,Unit,shape(),Member,Unit{},binding(False{})):
  Union.left_preserves(Unit,Vertices,Edges,Bool,Unit,Bool,Unit,Bool,Unit,Indices,Indices,left(),right(),identity(),identity(),arity,shape(),shape(),shape(),signature(),Graph.valid_identity(Bool,Unit,shape()),Unit{},binding(False{}),
    Bank.declared(Unit,Vertices,Edges,arity,Bool,Unit,Indices,shape(),left(),left_valid(),Unit{},Unit{}))

# [proof->req~dpgraph-pushout-data~1]
def declared_right() -> Diagram.Declared(Unit,Vertices,Edges,arity,Bool,Unit,shape(),Member,Unit{},binding(True{})):
  Union.right_preserves(Unit,Vertices,Edges,Bool,Unit,Bool,Unit,Bool,Unit,Indices,Indices,left(),right(),identity(),identity(),arity,shape(),shape(),shape(),signature(),Graph.valid_identity(Bool,Unit,shape()),Unit{},binding(True{}),
    Bank.declared(Unit,Vertices,Edges,arity,Bool,Unit,Indices,shape(),right(),right_valid(),Unit{},Unit{}))

def declared(+isolated: Bool) -> Diagram.Declared(Unit,Vertices,Edges,arity,Bool,Unit,shape(),Member,Unit{},binding(isolated)):
  match isolated:
    case False{}:
      declared_left()
    case True{}:
      declared_right()

# The fixed specification below is independent of the candidate checker.
def condition_sound(+isolated: Bool, accepted: {Bool.or(Bool.not(isolated),isolated) == True{} : Bool}) ->
    Diagram.Declared(Unit,Vertices,Edges,arity,Bool,Unit,shape(),Member,Unit{},binding(isolated)):
  declared(isolated)

def condition_complete(+isolated: Bool, member: Diagram.Declared(Unit,Vertices,Edges,arity,Bool,Unit,shape(),Member,Unit{},binding(isolated))) ->
    {Bool.or(Bool.not(isolated),isolated) == True{} : Bool}:
  match isolated:
    case False{}:
      {==}
    case True{}:
      {==}

def false_true(eq: {False{} == True{} : Bool}) -> Empty:
  Logic.false_true(eq)

# Equal edge actions do not erase an isolated vertex from a declaration.
# [proof->req~dpgraph-pushout-data~1]
def isolated_distinct(same: Graph.Same(Bool,Unit,Bool,Unit,binding(False{}),binding(True{}))) -> Empty:
  match same:
    case (vertices,edges):
      false_true(vertices(True{}))

# The input maps collapse both source vertices. No injectivity is assumed.
def collapse() -> Graph.Code<Bool,Unit,Bool,Unit>:
  Graph.Code{Fn.Code{x => False{}},Fn.identity(Unit)}

def collapse_valid() -> Graph.Valid(Bool,Unit,Bool,Unit,shape(),shape(),collapse()):
  (x => (False{},{==}),x => (x,({==},({==},{==}))))

def carrier() -> Cocone.Carrier<Bool,Unit,Bool,Unit,Bool,Unit,Bool,Unit,shape(),shape(),collapse(),collapse()>:
  Cocone.Carrier{shape(),endpoints(),identity(),identity(),
    (Graph.valid_identity(Bool,Unit,shape()),Graph.valid_identity(Bool,Unit,shape())),
    (Graph.valid_identity(Bool,Unit,shape()),Graph.valid_identity(Bool,Unit,shape())),
    Graph.refl(Bool,Unit,Bool,Unit,Graph.compose(Bool,Unit,Bool,Unit,Bool,Unit,collapse(),identity()))}

def lifted() -> Cocone.Lifted<Unit,Vertices,Edges,arity,Bool,Unit,Bool,Unit,Bool,Unit,Bool,Unit,Indices,Indices,shape(),shape(),left(),right(),collapse(),collapse()>:
  Cocone.lift(Unit,Vertices,Edges,arity,Bool,Unit,Bool,Unit,Bool,Unit,Bool,Unit,Indices,Indices,shape(),shape(),left(),right(),collapse(),collapse(),left_valid(),right_valid(),(signature(),signature()),carrier())

# [proof->req~dpgraph-pushout-data~1]
def square() -> Cocone.Commutes(Unit,Vertices,Edges,arity,Bool,Unit,Bool,Unit,Bool,Unit,Bool,Unit,Indices,Indices,shape(),shape(),left(),right(),collapse(),collapse(),lifted()):
  Cocone.commutes(Unit,Vertices,Edges,arity,Bool,Unit,Bool,Unit,Bool,Unit,Bool,Unit,Indices,Indices,shape(),shape(),left(),right(),collapse(),collapse(),Graph.realizes(Bool,Unit,Bool,Unit,shape(),shape(),collapse(),collapse_valid()),Graph.realizes(Bool,Unit,Bool,Unit,shape(),shape(),collapse(),collapse_valid()),lifted())

def unit_shape() -> Graph.Shape<Unit,Unit>:
  Graph.Shape{Fn.Code{x => Unit{}},Fn.Code{x => Unit{}}}

def to_unit() -> Graph.Code<Bool,Unit,Unit,Unit>:
  Graph.Code{Fn.Code{x => Unit{}},Fn.identity(Unit)}

def to_unit_valid() -> Graph.Valid(Bool,Unit,Unit,Unit,shape(),unit_shape(),to_unit()):
  (x => (Unit{},{==}),x => (x,({==},({==},{==}))))

# Noninjective legs make the two originally distinct declarations coincide.
# [proof->req~dpgraph-pushout-data~1]
def shared() -> Graph.Same(Bool,Unit,Unit,Unit,
    Graph.compose(Bool,Unit,Bool,Unit,Unit,Unit,binding(False{}),to_unit()),
    Graph.compose(Bool,Unit,Bool,Unit,Unit,Unit,binding(True{}),to_unit())):
  (x => {==},x => {==})

def shared_left() -> Union.Member(Unit,Vertices,Edges,Bool,Unit,Bool,Unit,Unit,Unit,Indices,Indices,left(),right(),to_unit(),to_unit(),Unit{},Graph.compose(Bool,Unit,Bool,Unit,Unit,Unit,binding(False{}),to_unit())):
  Union.left_member(Unit,Vertices,Edges,Bool,Unit,Bool,Unit,Unit,Unit,Indices,Indices,left(),right(),to_unit(),to_unit(),Unit{},binding(False{}),(Unit{},Graph.refl(Bool,Unit,Bool,Unit,binding(False{}))))

def shared_right() -> Union.Member(Unit,Vertices,Edges,Bool,Unit,Bool,Unit,Unit,Unit,Indices,Indices,left(),right(),to_unit(),to_unit(),Unit{},Graph.compose(Bool,Unit,Bool,Unit,Unit,Unit,binding(False{}),to_unit())):
  Union.extensional(Unit,Vertices,Edges,Bool,Unit,Bool,Unit,Unit,Unit,Indices,Indices,left(),right(),to_unit(),to_unit(),Unit{},Graph.compose(Bool,Unit,Bool,Unit,Unit,Unit,binding(True{}),to_unit()),Graph.compose(Bool,Unit,Bool,Unit,Unit,Unit,binding(False{}),to_unit()),Graph.sym(Bool,Unit,Unit,Unit,Graph.compose(Bool,Unit,Bool,Unit,Unit,Unit,binding(False{}),to_unit()),Graph.compose(Bool,Unit,Bool,Unit,Unit,Unit,binding(True{}),to_unit()),shared()),
    Union.right_member(Unit,Vertices,Edges,Bool,Unit,Bool,Unit,Unit,Unit,Indices,Indices,left(),right(),to_unit(),to_unit(),Unit{},binding(True{}),(Unit{},Graph.refl(Bool,Unit,Bool,Unit,binding(True{})))))

# An actually infinite declaration bank, retaining a natural-number index.
def nat_shape() -> Graph.Shape<Nat,Unit>:
  Graph.Shape{Fn.Code{x => 0n},Fn.Code{x => 0n}}

def nat_vertex(+n: Nat, x: Bool) -> Nat:
  match x:
    case False{}:
      0n
    case True{}:
      n

def naturals() -> Bank.Code<Unit,Vertices,Edges,Nat,Unit,Nats>:
  Bank.Code{p => n => x => nat_vertex(n,x),p => n => x => x}

def naturals_valid() -> Bank.Valid(Unit,Vertices,Edges,arity,Nat,Unit,Nats,nat_shape(),naturals()):
  p => n => (x => (nat_vertex(n,x),{==}),x => (x,({==},({==},{==}))))

# [proof->req~dpgraph-pushout-data~1]
def natural_declared(+n: Nat) -> Diagram.Declared(Unit,Vertices,Edges,arity,Nat,Unit,nat_shape(),Bank.Member(Unit,Vertices,Edges,Nat,Unit,Nats,naturals()),Unit{},Bank.binding(Unit,Vertices,Edges,Nat,Unit,Nats,naturals(),Unit{},n)):
  Bank.declared(Unit,Vertices,Edges,arity,Nat,Unit,Nats,nat_shape(),naturals(),naturals_valid(),Unit{},n)

def boolean(value: Bool) -> Nat:
  match value:
    case False{}:
      0n
    case True{}:
      1n

def observe_bool(-isolated: Bool, dec: Diagram.Declared(Unit,Vertices,Edges,arity,Bool,Unit,shape(),Member,Unit{},binding(isolated))) -> Nat:
  match dec:
    case ((vertices,edges),member):
      boolean(Fn.read_value(Bool,vertex(isolated,True{}),vertices(True{})))

def observe_nat(-n: Nat, dec: Diagram.Declared(Unit,Vertices,Edges,arity,Nat,Unit,nat_shape(),Bank.Member(Unit,Vertices,Edges,Nat,Unit,Nats,naturals()),Unit{},Bank.binding(Unit,Vertices,Edges,Nat,Unit,Nats,naturals(),Unit{},n))) -> Nat:
  match dec:
    case ((vertices,edges),member):
      Fn.read_value(Nat,nat_vertex(n,True{}),vertices(True{}))

def main() -> List<&2,Nat>:
  [boolean(Candidate.check(False{})),boolean(Candidate.check(True{})),observe_bool(False{},declared_left()),observe_bool(True{},declared_right()),observe_nat(5n,natural_declared(5n))]

# [proof->req~dpgraph-pushout-data~1]
def shared_declared_right() -> Diagram.Declared(Unit,Vertices,Edges,arity,Unit,Unit,unit_shape(),
    Union.Member(Unit,Vertices,Edges,Bool,Unit,Bool,Unit,Unit,Unit,Indices,Indices,left(),right(),to_unit(),to_unit()),
    Unit{},Graph.compose(Bool,Unit,Bool,Unit,Unit,Unit,binding(False{}),to_unit())):
  Union.right_preserves(Unit,Vertices,Edges,Bool,Unit,Bool,Unit,Unit,Unit,Indices,Indices,left(),right(),to_unit(),to_unit(),arity,shape(),shape(),unit_shape(),signature(),to_unit_valid(),Unit{},binding(True{}),
    Bank.declared(Unit,Vertices,Edges,arity,Bool,Unit,Indices,shape(),right(),right_valid(),Unit{},Unit{}))

# [proof->req~dpgraph-pushout-data~1]
def natural_union(+n: Nat) -> Diagram.Declared(Unit,Vertices,Edges,arity,Nat,Unit,nat_shape(),
    Union.Member(Unit,Vertices,Edges,Nat,Unit,Nat,Unit,Nat,Unit,Nats,Nats,naturals(),naturals(),Graph.identity(Nat,Unit),Graph.identity(Nat,Unit)),
    Unit{},Bank.binding(Unit,Vertices,Edges,Nat,Unit,Nats,naturals(),Unit{},n)):
  Union.left_preserves(Unit,Vertices,Edges,Nat,Unit,Nat,Unit,Nat,Unit,Nats,Nats,naturals(),naturals(),Graph.identity(Nat,Unit),Graph.identity(Nat,Unit),arity,nat_shape(),nat_shape(),nat_shape(),signature(),Graph.valid_identity(Nat,Unit,nat_shape()),Unit{},Bank.binding(Unit,Vertices,Edges,Nat,Unit,Nats,naturals(),Unit{},n),natural_declared(n))

def EmptyMember(p: Unit, b: Graph.Code<Bool,Unit,Bool,Unit>) -> Type:
  Empty

def left_predicate(p: Unit, b: Graph.Code<Bool,Unit,Bool,Unit>) -> Type:
  Bank.Member(Unit,Vertices,Edges,Bool,Unit,Indices,left(),p,b)

def right_predicate(p: Unit, b: Graph.Code<Bool,Unit,Bool,Unit>) -> Type:
  Bank.Member(Unit,Vertices,Edges,Bool,Unit,Indices,right(),p,b)

def empty_preserves(-Q: @p: Unit -> @b: Graph.Code<Bool,Unit,Bool,Unit> -> Type, +p: Unit, +b: Graph.Code<Bool,Unit,Bool,Unit>, dec: Diagram.Declared(Unit,Vertices,Edges,arity,Bool,Unit,shape(),EmptyMember,p,b)) ->
    Diagram.Declared(Unit,Vertices,Edges,arity,Bool,Unit,shape(),Q,p,Graph.compose(Bool,Unit,Bool,Unit,Bool,Unit,b,collapse())):
  match dec:
    case (valid,impossible):
      match impossible:

def empty_hom(-Q: @p: Unit -> @b: Graph.Code<Bool,Unit,Bool,Unit> -> Type) -> Diagram.Hom<Unit,Vertices,Edges,arity,Bool,Unit,Bool,Unit,shape(),shape(),EmptyMember,Q>:
  Diagram.Hom{collapse(),collapse_valid(),p => b => dec => empty_preserves(Q,p,b,dec)}

def meaning(p: Unit, b: Graph.Code<Bool,Unit,Nat,Unit>) -> Type:
  Unit

def model(-P: @p: Unit -> @b: Graph.Code<Bool,Unit,Bool,Unit> -> Type, +n: Nat) -> Model.Model<Unit,Vertices,Edges,arity,Bool,Unit,Nat,Unit,shape(),nat_shape(),P,meaning>:
  Model.Model{Bank.binding(Unit,Vertices,Edges,Nat,Unit,Nats,naturals(),Unit{},n),
    naturals_valid()(Unit{},n),p => b => declared => Unit{}}

# Distinct component models agree after the noninjective input maps; their
# semantic vertices range over Nat, independently of the Boolean syntax graph.
# [proof->req~dpgraph-pushout-data~1]
def compatible() -> Models.Compatible<Unit,Vertices,Edges,arity,Bool,Unit,Bool,Unit,Bool,Unit,Nat,Unit,shape(),shape(),nat_shape(),left_predicate,right_predicate,meaning,collapse(),collapse()>:
  Models.Compatible{model(left_predicate,0n),model(right_predicate,5n),(x => {==},x => {==})}

# [proof->req~dpgraph-model-reduct~1]
def restricted() -> Models.Restricted<Unit,Vertices,Edges,arity,Bool,Unit,Nat,Unit,shape(),nat_shape(),EmptyMember,meaning>:
  Models.restrict(Unit,Vertices,Edges,arity,Bool,Unit,Bool,Unit,Bool,Unit,Nat,Unit,shape(),shape(),shape(),nat_shape(),EmptyMember,left_predicate,right_predicate,meaning,empty_hom(left_predicate),empty_hom(right_predicate),compatible())

# The right-only declaration has no witness in the left image, although its
# edge action is identical. This is the omitted case in the mutation.
# [proof->req~dpgraph-pushout-data~1]
def left_only_rejects(member: Bank.Member(Unit,Vertices,Edges,Bool,Unit,Indices,left(),Unit{},binding(True{}))) -> Empty:
  match member:
    case (i,(vertices,edges)):
      false_true(vertices(True{}))

def ZeroOnly(n: Nat) -> Type:
  match n:
    case 0n:
      Unit
    case 1n+p:
      Empty

def zero_five(eq: {0n == 5n : Nat}) -> Empty:
  %eq : ZeroOnly(_)
  Unit{}

# Equal edge actions of two models do not suffice for compatibility.
# [proof->req~dpgraph-model-reduct~1]
def different_models(same: Graph.Same(Bool,Unit,Nat,Unit,
    Bank.binding(Unit,Vertices,Edges,Nat,Unit,Nats,naturals(),Unit{},0n),
    Bank.binding(Unit,Vertices,Edges,Nat,Unit,Nats,naturals(),Unit{},5n))) -> Empty:
  match same:
    case (vertices,edges):
      zero_five(vertices(True{}))
