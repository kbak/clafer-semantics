import Base
import ../syntax/Context.bend as Context
import ../syntax/Data.bend as Syntax
import ../syntax/Defaults.bend as Defaults
import ../syntax/Forest.bend as Forest
import ../syntax/Traversal.bend as Traversal
import ../../FormalCD/structure/Name.bend as Name

# Ordinary Clafer.Examples mixed resolved source: all containment occurrences,
# repeated display names, primitive/basic/set/bag and abstract declarations.
# [impl->req~clafer-resolved-syntax~1]
def decl(id: Nat,name: Name.Name,origin: Syntax.Origin,reference: Syntax.Reference,super: Maybe<&2,Context.DeclId>,authored: Bool,abstract: Bool,constraints: List<&2,Context.Constraint>) -> Syntax.Declaration:
  Syntax.Declaration{Context.DeclId{id},name,origin,reference,super,authored,abstract,Syntax.Multiplicity{None{},Defaults.one()},Syntax.GroupMultiplicity{None{},Syntax.Numeric{Defaults.unrestricted()}},constraints}

def root() -> Syntax.Declaration:
  decl(0n,Name.Name{"Sing",{==}},Syntax.SyntheticRoot{},Syntax.BasicReference{},None{},False{},False{},[])
def primitive() -> Syntax.Declaration:
  decl(1n,Name.Name{"int",{==}},Syntax.Primitive{Syntax.IntDomain{}},Syntax.BasicReference{},None{},False{},False{},[])
def basic(id: Nat) -> Syntax.Declaration:
  decl(id,Name.Name{"same",{==}},Syntax.User{},Syntax.BasicReference{},None{},False{},False{},[])
def set() -> Syntax.Declaration:
  decl(3n,Name.Name{"same",{==}},Syntax.User{},Syntax.SetReference{Context.DeclId{4n}},None{},False{},False{},[])
def bag() -> Syntax.Declaration:
  decl(4n,Name.Name{"same",{==}},Syntax.User{},Syntax.BagReference{Context.DeclId{3n}},None{},False{},False{},[])
def abstract() -> Syntax.Declaration:
  decl(5n,Name.Name{"Type",{==}},Syntax.User{},Syntax.BasicReference{},None{},True{},True{},[])
def abstract_reference() -> Syntax.Declaration:
  decl(6n,Name.Name{"RefType",{==}},Syntax.User{},Syntax.SetReference{Context.DeclId{2n}},None{},True{},True{},[])
def derived() -> Syntax.Declaration:
  decl(7n,Name.Name{"derived",{==}},Syntax.User{},Syntax.SetReference{Context.DeclId{2n}},Some{Context.DeclId{6n}},False{},False{},[])
def abstract_child() -> Syntax.Declaration:
  decl(8n,Name.Name{"same",{==}},Syntax.User{},Syntax.BasicReference{},None{},False{},True{},[])

def leaf(d: Syntax.Declaration) -> Forest.Tree:
  Forest.Tree{d,Forest.EmptyForest{}}

def sample_with(basic: Syntax.Declaration) -> Traversal.AST:
  Traversal.AST{Context.DeclId{0n},[Forest.branch(root(),[leaf(primitive()),leaf(basic),leaf(set()),leaf(bag()),leaf(derived())]),Forest.branch(abstract(),[leaf(abstract_child())]),leaf(abstract_reference())]}

def sample(id: Nat) -> Traversal.AST:
  sample_with(basic(id))

def original() -> Traversal.AST:
  sample(2n)

def with_super(d: Syntax.Declaration,super: Maybe<&2,Context.DeclId>) -> Syntax.Declaration:
  match d:
    case Syntax.Declaration{id,name,origin,reference,old,aa,ab,m,g,cs}: Syntax.Declaration{id,name,origin,reference,super,aa,ab,m,g,cs}

def with_reference(d: Syntax.Declaration,reference: Syntax.Reference) -> Syntax.Declaration:
  match d:
    case Syntax.Declaration{id,name,origin,old,super,aa,ab,m,g,cs}: Syntax.Declaration{id,name,origin,reference,super,aa,ab,m,g,cs}

def with_constraints(d: Syntax.Declaration,constraints: List<&2,Context.Constraint>) -> Syntax.Declaration:
  match d:
    case Syntax.Declaration{id,name,origin,reference,super,aa,ab,m,g,old}: Syntax.Declaration{id,name,origin,reference,super,aa,ab,m,g,constraints}

def under_root(children: List<&2,Forest.Tree>) -> Traversal.AST:
  Traversal.AST{Context.DeclId{0n},[Forest.branch(root(),children)]}

def duplicate() -> Traversal.AST:
  under_root([leaf(basic(2n)),leaf(basic(2n))])
def orphan() -> Traversal.AST:
  Traversal.AST{Context.DeclId{0n},[leaf(root()),leaf(basic(2n))]}
def bad_parents() -> Traversal.AST:
  under_root([leaf(basic(2n)),Forest.branch(decl(9n,Name.Name{"container",{==}},Syntax.User{},Syntax.BasicReference{},None{},False{},False{},[]),[leaf(with_super(derived(),Some{Context.DeclId{2n}}))])])
def bad_kind() -> Traversal.AST:
  under_root([leaf(with_super(basic(2n),Some{Context.DeclId{3n}})),leaf(set()),leaf(bag())])
def self_super() -> Traversal.AST:
  under_root([leaf(with_super(basic(2n),Some{Context.DeclId{2n}}))])
def cyclic_super() -> Traversal.AST:
  under_root([leaf(with_super(basic(2n),Some{Context.DeclId{3n}})),leaf(with_super(basic(3n),Some{Context.DeclId{2n}}))])
def bad_primitive() -> Traversal.AST:
  under_root([leaf(with_reference(primitive(),Syntax.SetReference{Context.DeclId{2n}})),leaf(basic(2n))])

def boundary(scope: List<&2,Context.DeclId>,domain: List<&2,Context.DeclId>) -> Context.Constraint:
  Context.Constraint{0n,Context.DeclId{2n},scope,[Context.Binder{Context.BinderId{0n},Name.Name{"x",{==}},domain}]}
def bad_scope() -> Traversal.AST:
  sample_with(with_constraints(basic(2n),[boundary([Context.DeclId{99n}],[Context.DeclId{3n},Context.DeclId{3n}])]))
def bad_domain() -> Traversal.AST:
  sample_with(with_constraints(basic(2n),[boundary([Context.DeclId{3n},Context.DeclId{3n},Context.DeclId{4n}],[Context.DeclId{99n}])]))
