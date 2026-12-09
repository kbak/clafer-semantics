import Base
import ./SourceFixture.bend as Source
import ./Occurrence.bend as Occurrence
import ./Facts.bend as Facts
import ../syntax/Context.bend as Context
import ../syntax/Data.bend as Syntax
import ../syntax/Defaults.bend as Defaults
import ../syntax/Traversal.bend as Traversal
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../FormalCD/structure/Name.bend as Name

# Constructive equality eliminators for the finite fixture only. No generic
# well-formedness premise or native function/proof extensionality is used.
def present(-A: Data,value: Maybe<&2,A>) -> Bool:
  match value:
    case None{}: False{}
    case Some{x}: True{}

def none_some(-A: Data,+x: A,h: {None{} == Some{x} : Maybe<&2,A>}) -> Empty:
  Logic.false_true(Equal.cong(Maybe<&2,A>,Bool,present(A),None{},Some{x},h))

def some_none(-A: Data,+x: A,h: {Some{x} == None{} : Maybe<&2,A>}) -> Empty:
  none_some(A,x,Equal.sym(Maybe<&2,A>,Some{x},None{},h))

def id_default(value: Maybe<&2,Context.DeclId>) -> Context.DeclId:
  match value:
    case None{}: Context.DeclId{0n}
    case Some{id}: id

def some_id(+a: Context.DeclId,+b: Context.DeclId,h: {Some{a} == Some{b} : Maybe<&2,Context.DeclId>}) -> {a == b : Context.DeclId}:
  Equal.cong(Maybe<&2,Context.DeclId>,Context.DeclId,id_default,Some{a},Some{b},h)

def not_id(+a: Nat,+b: Nat,no: {Nat.is_eq(a,b) == False{} : Bool},h: {Context.DeclId{a} == Context.DeclId{b} : Context.DeclId}) -> Empty:
  Logic.false_true(Equal.trans(Bool,False{},Nat.is_eq(a,b),True{},Equal.sym(Bool,Nat.is_eq(a,b),False{},no),Facts.eq_complete(a,b,Equal.cong(Context.DeclId,Nat,Context.decl_value,Context.DeclId{a},Context.DeclId{b},h),Facts.eq_refl(a))))

def not_some_id(+a: Nat,+b: Nat,no: {Nat.is_eq(a,b) == False{} : Bool},h: {Some{Context.DeclId{a}} == Some{Context.DeclId{b}} : Maybe<&2,Context.DeclId>}) -> Empty:
  not_id(a,b,no,some_id(Context.DeclId{a},Context.DeclId{b},h))

def synthetic(origin: Syntax.Origin) -> Bool:
  match origin:
    case Syntax.SyntheticRoot{}: True{}
    case Syntax.Primitive{domain}: False{}
    case Syntax.User{}: False{}

def primitive(origin: Syntax.Origin) -> Bool:
  match origin:
    case Syntax.SyntheticRoot{}: False{}
    case Syntax.Primitive{domain}: True{}
    case Syntax.User{}: False{}

def not_root(+origin: Syntax.Origin,no: {synthetic(origin) == False{} : Bool},same: {origin == Syntax.SyntheticRoot{} : Syntax.Origin}) -> Empty:
  Logic.false_true(Equal.trans(Bool,False{},synthetic(origin),True{},Equal.sym(Bool,synthetic(origin),False{},no),Equal.cong(Syntax.Origin,Bool,synthetic,origin,Syntax.SyntheticRoot{},same)))

def not_primitive(+origin: Syntax.Origin,+domain: Syntax.PrimitiveDomain,no: {primitive(origin) == False{} : Bool},same: {origin == Syntax.Primitive{domain} : Syntax.Origin}) -> Empty:
  Logic.false_true(Equal.trans(Bool,False{},primitive(origin),True{},Equal.sym(Bool,primitive(origin),False{},no),Equal.cong(Syntax.Origin,Bool,primitive,origin,Syntax.Primitive{domain},same)))

def domain(origin: Syntax.Origin) -> Syntax.PrimitiveDomain:
  match origin:
    case Syntax.SyntheticRoot{}: Syntax.IntDomain{}
    case Syntax.Primitive{domain}: domain
    case Syntax.User{}: Syntax.IntDomain{}

def primitive_name(+d: Syntax.PrimitiveDomain,same: {Syntax.Primitive{Syntax.IntDomain{}} == Syntax.Primitive{d} : Syntax.Origin}) -> Name.Same(Name.Name{"int",{==}},Syntax.primitive_name(d)):
  Equal.cong(Syntax.PrimitiveDomain,String,x => Name.text(Syntax.primitive_name(x)),Syntax.IntDomain{},d,Equal.cong(Syntax.Origin,Syntax.PrimitiveDomain,domain,Syntax.Primitive{Syntax.IntDomain{}},Syntax.Primitive{d},same))

def defaults_parent(+d: Syntax.Declaration,+p: Maybe<&2,Syntax.Declaration>,+q: Maybe<&2,Syntax.Declaration>,+s: Maybe<&2,Syntax.Declaration>,same: {p == q : Maybe<&2,Syntax.Declaration>},proof: Defaults.Defaults(d,p,s)) -> Defaults.Defaults(d,q,s):
  %same : Defaults.Defaults(d,_,s)
  proof

def defaults_super(+d: Syntax.Declaration,+p: Maybe<&2,Syntax.Declaration>,+s: Maybe<&2,Syntax.Declaration>,+t: Maybe<&2,Syntax.Declaration>,same: {s == t : Maybe<&2,Syntax.Declaration>},proof: Defaults.Defaults(d,p,s)) -> Defaults.Defaults(d,p,t):
  %same : Defaults.Defaults(d,p,_)
  proof
