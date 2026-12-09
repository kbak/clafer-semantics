import Base
import ./Context.bend as Context
import ./Data.bend as Syntax
import ../../FormalCD/structure/Name.bend as Name
import ../../DPGraph/signature/Vocabulary.bend as Bounds

# These are resolved values, not a full AST well-formedness claim. Containment
# alone drives traversal; the reciprocal reference identifiers remain metadata.
# [impl->req~clafer-resolved-syntax~1]
def one() -> Bounds.Range:
  Bounds.Range{1n,Bounds.Finite{1n}}

def optional() -> Bounds.Range:
  Bounds.Range{0n,Bounds.Finite{1n}}

def unrestricted() -> Bounds.Range:
  Bounds.Range{0n,Bounds.Unbounded{}}

def override_range() -> Bounds.Range:
  Bounds.Range{2n,Bounds.Finite{3n}}

def repeated_name() -> Name.Name:
  Name.Name{"répété",{==}}

def binder() -> Context.Binder:
  Context.Binder{Context.BinderId{7n},Name.Name{"x",{==}},[Context.DeclId{2n},Context.DeclId{1n},Context.DeclId{2n}]}

# [impl->req~clafer-constraint-boundary~1]
def constraint() -> Context.Constraint:
  Context.Constraint{9n,Context.DeclId{1n},[Context.DeclId{1n},Context.DeclId{2n},Context.DeclId{1n}],[binder()]}

def root() -> Syntax.Declaration:
  Syntax.Declaration{Context.DeclId{0n},Name.Name{"root",{==}},Syntax.SyntheticRoot{},Syntax.BasicReference{},None{},False{},False{},Syntax.Multiplicity{None{},one()},Syntax.GroupMultiplicity{Some{Syntax.Opt{}},Syntax.Opt{}},[]}

def first() -> Syntax.Declaration:
  Syntax.Declaration{Context.DeclId{1n},repeated_name(),Syntax.User{},Syntax.SetReference{Context.DeclId{2n}},Some{Context.DeclId{2n}},False{},False{},Syntax.Multiplicity{None{},optional()},Syntax.GroupMultiplicity{None{},Syntax.Opt{}},[constraint(),constraint()]}

def second() -> Syntax.Declaration:
  Syntax.Declaration{Context.DeclId{2n},repeated_name(),Syntax.User{},Syntax.BagReference{Context.DeclId{1n}},None{},False{},False{},Syntax.Multiplicity{None{},optional()},Syntax.GroupMultiplicity{Some{Syntax.Opt{}},Syntax.Opt{}},[]}

def leaf() -> Syntax.Declaration:
  Syntax.Declaration{Context.DeclId{3n},Name.Name{"葉",{==}},Syntax.User{},Syntax.BasicReference{},None{},False{},False{},Syntax.Multiplicity{Some{override_range()},override_range()},Syntax.GroupMultiplicity{None{},Syntax.Numeric{unrestricted()}},[]}

def abstract_parent() -> Syntax.Declaration:
  Syntax.Declaration{Context.DeclId{20n},Name.Name{"abstract",{==}},Syntax.User{},Syntax.BasicReference{},None{},True{},True{},Syntax.Multiplicity{None{},one()},Syntax.GroupMultiplicity{None{},Syntax.Numeric{unrestricted()}},[]}

def abstract_child() -> Syntax.Declaration:
  Syntax.Declaration{Context.DeclId{21n},Name.Name{"child",{==}},Syntax.User{},Syntax.BasicReference{},None{},False{},True{},Syntax.Multiplicity{None{},one()},Syntax.GroupMultiplicity{None{},Syntax.Numeric{unrestricted()}},[]}

# [proof->req~clafer-resolved-syntax~1]
def repeated_names() -> Name.Same(Syntax.name(first()),Syntax.name(second())):
  {==}

def first_identity() -> {Context.decl_value(Syntax.id(first())) == 1n : Nat}:
  {==}

def second_identity() -> {Context.decl_value(Syntax.id(second())) == 2n : Nat}:
  {==}

def first_reference() -> {Syntax.target(Syntax.reference(first())) == Some{Syntax.id(second())} : Maybe<&2,Context.DeclId>}:
  {==}

def second_reference() -> {Syntax.target(Syntax.reference(second())) == Some{Syntax.id(first())} : Maybe<&2,Context.DeclId>}:
  {==}

def first_super() -> {Syntax.super(first()) == Some{Syntax.id(second())} : Maybe<&2,Context.DeclId>}:
  {==}

# [proof->req~clafer-constraint-boundary~1]
def repeated_constraints() -> {Syntax.constraints(first()) == [constraint(),constraint()] : List<&2,Context.Constraint>}:
  {==}

def repeated_scope() -> {Context.constraint_scope(constraint()) == [Context.DeclId{1n},Context.DeclId{2n},Context.DeclId{1n}] : List<&2,Context.DeclId>}:
  {==}

def repeated_domain() -> {Context.binder_domain(binder()) == [Context.DeclId{2n},Context.DeclId{1n},Context.DeclId{2n}] : List<&2,Context.DeclId>}:
  {==}

# Primitive-domain declarations preserve the selected domain and its canonical
# Unicode name independently of raw IDs; their placement is a later WF check.
def primitive(+domain: Syntax.PrimitiveDomain,id: Nat) -> Syntax.Declaration:
  Syntax.Declaration{Context.DeclId{id},Syntax.primitive_name(domain),Syntax.Primitive{domain},Syntax.BasicReference{},None{},False{},False{},Syntax.Multiplicity{None{},one()},Syntax.GroupMultiplicity{None{},Syntax.Numeric{unrestricted()}},[]}

# [proof->req~clafer-resolved-syntax~1]
def primitive_origin(+domain: Syntax.PrimitiveDomain,+id: Nat) -> {Syntax.origin(primitive(domain,id)) == Syntax.Primitive{domain} : Syntax.Origin}:
  {==}

def primitive_name(+domain: Syntax.PrimitiveDomain,+id: Nat) -> Name.Same(Syntax.name(primitive(domain,id)),Syntax.primitive_name(domain)):
  {==}
