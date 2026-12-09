import Base
import ../metamodel/Declarations.bend as Declarations
import ../metamodel/Shape.bend as Shape
import ../metamodel/Vocabulary.bend as Meta
import ../vocabulary/Formula.bend as Formula
import ../vocabulary/Extension.bend as Extension
import ../../DPGraph/signature/Index.bend as Index
import ./Arity.bend as Arity
import ../metamodel/Bindings.bend as Bindings
import ../realization/Arguments.bend as Arguments
import ../realization/Conditions.bend as Conditions
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ./Classifier.bend as Classifier
import ./Decision.bend as Decision
import ../canonical_restrictions/Source.bend as Source
import ../canonical_restrictions/LiteralKey.bend as LiteralKey
import ../canonical_restrictions/Choice.bend as Choice
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/family/Dependent.bend as Dependent
import ../../DPGraph/isomorphism/Iso.bend as Iso
import ../../DPGraph/admitted/Span.bend as Ends
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../realization/Bank.bend as Bank
import ./Declarations.bend as Inventory
import ./Declarations.bend as ExportDeclarations
import ./ArityLaws.bend as ExportArityLaws
import ./Classifier.bend as ExportClassifier
import ./Separation.bend as ExportSeparation
import ./Bank.bend as ExportBank
import ./Enumeration.bend as ExportEnumeration

# [proof->req~formalcd-metamodel-self-instance~1]
law declarations_declaration_index:
  @+d: Declarations.Declaration -> {ExportDeclarations.declaration(ExportDeclarations.index(d)) == d : Declarations.Declaration}

# [proof->req~formalcd-metamodel-self-instance~1]
law declarations_index_declaration:
  @+i: Index.At(30n) -> {ExportDeclarations.index(ExportDeclarations.declaration(i)) == i : Index.At(30n)}

# [proof->req~formalcd-metamodel-self-instance~1]
law aritylaws_arrow_index:
  @+d: Declarations.Declaration -> @+a: Arity.Arrows(d) -> {Arity.arrow(d,Arity.index(d,a)) == a : Arity.Arrows(d)}

# [proof->req~formalcd-metamodel-self-instance~1]
law aritylaws_index_arrow:
  @+d: Declarations.Declaration -> @+i: Index.At(Arity.count(d)) -> {Arity.index(d,Arity.arrow(d,i)) == i : Index.At(Arity.count(d))}

# [proof->req~formalcd-metamodel-self-instance~1]
law classifier_classifies:
  @+d: Declarations.Declaration -> @+i: Arity.Arrows(d) -> {ExportClassifier.classify(ExportClassifier.group(d),ExportClassifier.evaluate(d,i)) == d : Declarations.Declaration}

# [proof->req~formalcd-metamodel-self-instance~1]
law classifier_supported:
  Conditions.Supported(Declarations.Declaration,Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,Declarations.declaration)

# [proof->req~formalcd-metamodel-self-instance~1]
law separation_separated:
  LiteralKey.Separated(Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Declarations.declaration,Classifier.evaluate)

# [proof->req~formalcd-metamodel-self-instance~1]
law bank_unique:
  @+f: Declarations.Declaration -> @+g: Declarations.Declaration -> @same: Formula.Same(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,Declarations.declaration(f),Declarations.declaration(g)) -> {f == g : Declarations.Declaration}

# [proof->req~formalcd-metamodel-self-instance~1]
law bank_exact:
  Bank.Exact<Declarations.Declaration,Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Shape.Node,Shape.Edge,Shape.shape(),Declarations.declaration,Declarations.declarations>

# [proof->req~formalcd-metamodel-self-instance~1]
law bank_arguments:
  Arguments.Exact<Declarations.Declaration,Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,Declarations.declaration,Classifier.evaluate>

# [proof->req~formalcd-metamodel-self-instance~1]
law enumeration_thirty_formulas:
  {List.length(&2,Declarations.Declaration,ExportEnumeration.declarations()) == 30n : Nat}

# [proof->req~formalcd-metamodel-self-instance~1]
law enumeration_forty_six_arguments:
  {List.length(&2,ExportEnumeration.Occurrence,ExportEnumeration.arguments()) == 46n : Nat}

# [proof->req~formalcd-metamodel-self-instance~1]
law enumeration_declaration_at:
  @+i: Index.At(30n) -> {List.get(&2,Declarations.Declaration,ExportEnumeration.declarations(),Index.value(30n,i)) == Some{Inventory.declaration(i)} : Maybe<&2,Declarations.Declaration>}

# [proof->req~formalcd-metamodel-self-instance~1]
law enumeration_arrow_length:
  @+d: Declarations.Declaration -> {List.length(&2,ExportEnumeration.Occurrence,ExportEnumeration.arrows(d)) == Arity.count(d) : Nat}

# [proof->req~formalcd-metamodel-self-instance~1]
law enumeration_arrow_at:
  @+d: Declarations.Declaration -> @+i: Index.At(Arity.count(d)) -> {List.get(&2,ExportEnumeration.Occurrence,ExportEnumeration.arrows(d),Index.value(Arity.count(d),i)) == Some{ExportEnumeration.Occurrence{d,Arity.arrow(d,i)}} : Maybe<&2,ExportEnumeration.Occurrence>}
