import Base
import ../canonical_restrictions/Fixture.bend as Syntax
import ../realization/Arguments.bend as Exact
import ../vocabulary/Formula.bend as Formula
import ../../DPGraph/semantic/Function.bend as Fn

# Selecting a different declared full formula changes its actual occurrence
# carrier. Both choices remain well-typed and preserve full-binding admission.
# [impl->req~formalcd-realization-boundaries~1]
def repeated() -> Bool:
  True{}

def decode_at(flag: Bool,f: Unit) -> Formula.Code<Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge>:
  match flag:
    case False{}: Syntax.zero_decode(f)
    case True{}: Syntax.positive_decode(f)

def evaluate_at(+flag: Bool,f: Unit,i: Syntax.edges(Formula.symbol(Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,decode_at(flag,f)))) -> Syntax.Edge:
  match flag:
    case False{}: Syntax.zero_evaluate(f,i)
    case True{}: Syntax.positive_evaluate(f,i)

def decode() -> Unit -> Formula.Code<Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge>:
  decode_at(repeated())

def evaluate() -> @f: Unit -> Syntax.edges(Formula.symbol(Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,decode()(f))) -> Syntax.Edge:
  evaluate_at(repeated())

def valid_at(+flag: Bool,+f: Unit) -> Formula.Valid(Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.arity,Bool,Syntax.Edge,Syntax.shape(),decode_at(flag,f)):
  match flag:
    case False{}: Syntax.zero_valid()
    case True{}: Syntax.full_valid(True{})

# [proof->req~formalcd-formula-identity~1]
def valid(+f: Unit) -> Formula.Valid(Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.arity,Bool,Syntax.Edge,Syntax.shape(),decode()(f)):
  valid_at(repeated(),f)

def arguments_at(+flag: Bool) -> Exact.Exact<Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,decode_at(flag),evaluate_at(flag)>:
  match flag:
    case False{}: Exact.Exact{Syntax.zero_argument_live,Syntax.zero_argument_target}
    case True{}: Exact.Exact{f => i => (Syntax.repeated_edge(i),{==}),f => i => {==}}

# [proof->req~formalcd-metamodel-realization~1]
def arguments() -> Exact.Exact<Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,decode(),evaluate()>:
  arguments_at(repeated())

def formulas() -> Fn.Realizes(Unit,Formula.Code<Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge>,Fn.Code{decode()}):
  f => (decode()(f),{==})

# Complete enumeration is over the original arity carrier, not distinct values.
def occurrences_at(+flag: Bool) -> List<&2,Syntax.edges(Formula.symbol(Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,decode_at(flag,Unit{})))>:
  match flag:
    case False{}: []
    case True{}: [False{},True{}]

def occurrences() -> List<&2,Syntax.edges(Formula.symbol(Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,decode()(Unit{})))>:
  occurrences_at(repeated())

# A membership proof for the complete original occurrence list.
def Listed(-T: Data,-x: T,xs: List<&2,T>) -> Data:
  match xs:
    case []: Empty
    case first <> rest: Either<&2,&2,{x == first : T},Listed(T,x,rest)>

# [proof->req~span-family-correspondence~1]
def complete_at(+flag: Bool,+i: Syntax.edges(Formula.symbol(Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,decode_at(flag,Unit{})))) -> Listed(Syntax.edges(Formula.symbol(Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,decode_at(flag,Unit{}))),i,occurrences_at(flag)):
  match flag:
    case False{}: i
    case True{}:
      match i:
        case False{}: Inl{{==}}
        case True{}: Inr{Inl{{==}}}

# [proof->req~span-family-correspondence~1]
def complete(+i: Syntax.edges(Formula.symbol(Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,decode()(Unit{})))) -> Listed(Syntax.edges(Formula.symbol(Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,decode()(Unit{}))),i,occurrences()):
  complete_at(repeated(),i)
