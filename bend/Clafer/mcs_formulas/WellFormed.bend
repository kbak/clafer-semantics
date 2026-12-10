import Base
import ./Code.bend as Code
import ./Arguments.bend as Arguments
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram


# The two original constraints are independent. In particular zero-arrow
# formulas remain legal in the generic typed formula and declaration APIs.
def TotalArgs(-C: Data,-V: Data,-E: Data,-F: Data,-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,code: Code.Code<C,V,E,F,S,A,R>) -> Type:
  match code:
    case Code.Code{owners,formulas}: @+id: F -> Arguments.Args(S,A,R,V,E,formulas(id))

def LiteralKey(-C: Data,-V: Data,-E: Data,-F: Data,-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,code: Code.Code<C,V,E,F,S,A,R>) -> Type:
  match code:
    case Code.Code{owners,formulas}:
      @+i: F -> @+j: F -> {Formula.symbol(S,A,R,V,E,formulas(i)) == Formula.symbol(S,A,R,V,E,formulas(j)) : S} ->
        Arguments.SameBag(S,A,R,V,E,formulas(i),formulas(j)) -> {i == j : F}

# [impl->req~clafer-mcs-formulas~1]
type WellFormed<-C: Data,-V: Data,-E: Data,-F: Data,-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,-code: Code.Code<C,V,E,F,S,A,R>> is Type:
  WellFormed{total_args: TotalArgs(C,V,E,F,S,A,R,code),literal_key: LiteralKey(C,V,E,F,S,A,R,code)}

def EmptyArgs(-C: Data,-V: Data,-E: Data,-F: Data,-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,code: Code.Code<C,V,E,F,S,A,R>,-id: F) -> Type:
  match code:
    case Code.Code{owners,formulas}: Arguments.Args(S,A,R,V,E,formulas(id)) -> Empty

# [proof->req~clafer-mcs-formulas~1]
def no_zero_arrow(-C: Data,-V: Data,-E: Data,-F: Data,-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,+code: Code.Code<C,V,E,F,S,A,R>,valid: WellFormed<C,V,E,F,S,A,R,code>,+id: F,empty: EmptyArgs(C,V,E,F,S,A,R,code,id)) -> Empty:
  match code:
    case Code.Code{owners,formulas}:
      match valid:
        case WellFormed{total,key}: empty(total(id))

def move_bag(-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,-V: Data,-E: Data,-f: Formula.Code<S,A,R,V,E>,-g: Formula.Code<S,A,R,V,E>,-f2: Formula.Code<S,A,R,V,E>,-g2: Formula.Code<S,A,R,V,E>,
    first: {f == f2 : Formula.Code<S,A,R,V,E>},second: {g == g2 : Formula.Code<S,A,R,V,E>},same: Arguments.SameBag(S,A,R,V,E,f,g)) -> Arguments.SameBag(S,A,R,V,E,f2,g2):
  %second : Arguments.SameBag(S,A,R,V,E,f2,_)
  %first : Arguments.SameBag(S,A,R,V,E,_,g)
  same

def use_observed(-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,-V: Data,-E: Data,-F: Data,-i: F,-j: F,
    -expected: Formula.Code<S,A,R,V,E>,-expected2: Formula.Code<S,A,R,V,E>,+f: Formula.Code<S,A,R,V,E>,+g: Formula.Code<S,A,R,V,E>,
    +first: {f == expected : Formula.Code<S,A,R,V,E>},+second: {g == expected2 : Formula.Code<S,A,R,V,E>},
    key: {Formula.symbol(S,A,R,V,E,expected) == Formula.symbol(S,A,R,V,E,expected2) : S} -> Arguments.SameBag(S,A,R,V,E,expected,expected2) -> {i == j : F},
    proof: ({Formula.symbol(S,A,R,V,E,f) == Formula.symbol(S,A,R,V,E,g) : S} & Arguments.SameBag(S,A,R,V,E,f,g))) -> {i == j : F}:
  match proof:
    case (symbols,bags):
      key(Equal.trans(S,Formula.symbol(S,A,R,V,E,expected),Formula.symbol(S,A,R,V,E,f),Formula.symbol(S,A,R,V,E,expected2),
        Equal.sym(S,Formula.symbol(S,A,R,V,E,f),Formula.symbol(S,A,R,V,E,expected),Equal.cong(Formula.Code<S,A,R,V,E>,S,Formula.symbol(S,A,R,V,E),f,expected,first)),
        Equal.trans(S,Formula.symbol(S,A,R,V,E,f),Formula.symbol(S,A,R,V,E,g),Formula.symbol(S,A,R,V,E,expected2),symbols,Equal.cong(Formula.Code<S,A,R,V,E>,S,Formula.symbol(S,A,R,V,E),g,expected2,second))),
        move_bag(S,A,R,V,E,f,g,expected,expected2,first,second,bags))

# Full formula equality implies equal IDs using the literal key alone. The
# actual formulas are tied to the fixed bank by same-function observations.
# [proof->req~clafer-mcs-formulas~1]
def formula_injective(-C: Data,-V: Data,-E: Data,-F: Data,-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,+code: Code.Code<C,V,E,F,S,A,R>,key: LiteralKey(C,V,E,F,S,A,R,code),+i: F,+j: F,+f: Formula.Code<S,A,R,V,E>,+g: Formula.Code<S,A,R,V,E>,
    first: Fn.At(F,Formula.Code<S,A,R,V,E>,Code.formulas(C,V,E,F,S,A,R,code),i,f),second: Fn.At(F,Formula.Code<S,A,R,V,E>,Code.formulas(C,V,E,F,S,A,R,code),j,g),same: Formula.Same(S,A,R,V,E,f,g)) -> {i == j : F}:
  match code:
    case Code.Code{owners,formulas}:
      use_observed(S,A,R,V,E,F,i,j,formulas(i),formulas(j),f,g,first,second,key(i,j),Arguments.of_formula_same(S,A,R,V,E,f,g,same))

# [proof->req~clafer-mcs-formulas~1]
def well_formed_injective(-C: Data,-V: Data,-E: Data,-F: Data,-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,+code: Code.Code<C,V,E,F,S,A,R>,valid: WellFormed<C,V,E,F,S,A,R,code>,+i: F,+j: F,+f: Formula.Code<S,A,R,V,E>,+g: Formula.Code<S,A,R,V,E>,
    first: Fn.At(F,Formula.Code<S,A,R,V,E>,Code.formulas(C,V,E,F,S,A,R,code),i,f),second: Fn.At(F,Formula.Code<S,A,R,V,E>,Code.formulas(C,V,E,F,S,A,R,code),j,g),same: Formula.Same(S,A,R,V,E,f,g)) -> {i == j : F}:
  match valid:
    case WellFormed{total,key}: formula_injective(C,V,E,F,S,A,R,code,key,i,j,f,g,first,second,same)
