import Base
import ./Data.bend as Syntax
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/semantic/Fixture.bend as Logic

# SoSyM section 5.5: basic cannot specialize a reference; a bag cannot
# specialize a set. This law is independent of the executable truth table.
# [impl->req~clafer-input-wellformedness~1]
def CanExtend(-sub: Syntax.DeclKind,-sup: Syntax.DeclKind) -> Type:
  ({sub == Syntax.Basic{} : Syntax.DeclKind} -> {sup == Syntax.Basic{} : Syntax.DeclKind}) &
  ({sub == Syntax.ReferenceBag{} : Syntax.DeclKind} -> {sup == Syntax.ReferenceSet{} : Syntax.DeclKind} -> Empty)

def check(sub: Syntax.DeclKind,sup: Syntax.DeclKind) -> Bool:
  match sub:
    case Syntax.Basic{}:
      match sup:
        case Syntax.Basic{}: True{}
        case Syntax.ReferenceSet{}: False{}
        case Syntax.ReferenceBag{}: False{}
    case Syntax.ReferenceSet{}: True{}
    case Syntax.ReferenceBag{}:
      match sup:
        case Syntax.Basic{}: True{}
        case Syntax.ReferenceSet{}: False{}
        case Syntax.ReferenceBag{}: True{}

def is_basic(kind: Syntax.DeclKind) -> Bool:
  match kind:
    case Syntax.Basic{}: True{}
    case Syntax.ReferenceSet{}: False{}
    case Syntax.ReferenceBag{}: False{}

def is_bag(kind: Syntax.DeclKind) -> Bool:
  match kind:
    case Syntax.Basic{}: False{}
    case Syntax.ReferenceSet{}: False{}
    case Syntax.ReferenceBag{}: True{}

def is_set(kind: Syntax.DeclKind) -> Bool:
  match kind:
    case Syntax.Basic{}: False{}
    case Syntax.ReferenceSet{}: True{}
    case Syntax.ReferenceBag{}: False{}

def not_basic(+kind: Syntax.DeclKind,absent: {is_basic(kind) == False{} : Bool},same: {kind == Syntax.Basic{} : Syntax.DeclKind}) -> Empty:
  Logic.false_true(Equal.trans(Bool,False{},is_basic(kind),True{},Equal.sym(Bool,is_basic(kind),False{},absent),Equal.cong(Syntax.DeclKind,Bool,is_basic,kind,Syntax.Basic{},same)))

def not_bag(+kind: Syntax.DeclKind,absent: {is_bag(kind) == False{} : Bool},same: {kind == Syntax.ReferenceBag{} : Syntax.DeclKind}) -> Empty:
  Logic.false_true(Equal.trans(Bool,False{},is_bag(kind),True{},Equal.sym(Bool,is_bag(kind),False{},absent),Equal.cong(Syntax.DeclKind,Bool,is_bag,kind,Syntax.ReferenceBag{},same)))

def not_set(+kind: Syntax.DeclKind,absent: {is_set(kind) == False{} : Bool},same: {kind == Syntax.ReferenceSet{} : Syntax.DeclKind}) -> Empty:
  Logic.false_true(Equal.trans(Bool,False{},is_set(kind),True{},Equal.sym(Bool,is_set(kind),False{},absent),Equal.cong(Syntax.DeclKind,Bool,is_set,kind,Syntax.ReferenceSet{},same)))

# [proof->req~clafer-input-wellformedness~1]
def sound(+sub: Syntax.DeclKind,+sup: Syntax.DeclKind,yes: {check(sub,sup) == True{} : Bool}) -> CanExtend(sub,sup):
  match sub:
    case Syntax.Basic{}:
      match sup:
        case Syntax.Basic{}: (same => {==},same => target => not_bag(Syntax.Basic{},{==},same))
        case Syntax.ReferenceSet{}: Index.absurd(CanExtend(sub,sup),Logic.false_true(yes))
        case Syntax.ReferenceBag{}: Index.absurd(CanExtend(sub,sup),Logic.false_true(yes))
    case Syntax.ReferenceSet{}:
      (same => Index.absurd({sup == Syntax.Basic{} : Syntax.DeclKind},not_basic(Syntax.ReferenceSet{},{==},same)),same => target => not_bag(Syntax.ReferenceSet{},{==},same))
    case Syntax.ReferenceBag{}:
      match sup:
        case Syntax.Basic{}:
          (same => Index.absurd({sup == Syntax.Basic{} : Syntax.DeclKind},not_basic(Syntax.ReferenceBag{},{==},same)),same => target => not_set(Syntax.Basic{},{==},target))
        case Syntax.ReferenceSet{}: Index.absurd(CanExtend(sub,sup),Logic.false_true(yes))
        case Syntax.ReferenceBag{}:
          (same => Index.absurd({sup == Syntax.Basic{} : Syntax.DeclKind},not_basic(Syntax.ReferenceBag{},{==},same)),same => target => not_set(Syntax.ReferenceBag{},{==},target))

# [proof->req~clafer-input-wellformedness~1]
def complete(+sub: Syntax.DeclKind,+sup: Syntax.DeclKind,proof: CanExtend(sub,sup)) -> {check(sub,sup) == True{} : Bool}:
  match sub:
    case Syntax.Basic{}:
      match sup:
        case Syntax.Basic{}: {==}
        case Syntax.ReferenceSet{}:
          match proof:
            case (basic,bag): Index.absurd({False{} == True{} : Bool},not_basic(Syntax.ReferenceSet{},{==},basic({==})))
        case Syntax.ReferenceBag{}:
          match proof:
            case (basic,bag): Index.absurd({False{} == True{} : Bool},not_basic(Syntax.ReferenceBag{},{==},basic({==})))
    case Syntax.ReferenceSet{}: {==}
    case Syntax.ReferenceBag{}:
      match sup:
        case Syntax.Basic{}: {==}
        case Syntax.ReferenceSet{}:
          match proof:
            case (basic,bag): Index.absurd({False{} == True{} : Bool},bag({==},{==}))
        case Syntax.ReferenceBag{}: {==}
