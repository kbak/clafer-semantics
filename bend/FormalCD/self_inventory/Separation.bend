import Base
import ./Arity.bend as Arity
import ./Classifier.bend as Classifier
import ./Decision.bend as Decision
import ../metamodel/Declarations.bend as Declarations
import ../metamodel/Shape.bend as Shape
import ../metamodel/Vocabulary.bend as Meta
import ../vocabulary/Extension.bend as Extension
import ../canonical_restrictions/Source.bend as Source
import ../canonical_restrictions/LiteralKey.bend as LiteralKey
import ../canonical_restrictions/Choice.bend as Choice
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/family/Dependent.bend as Dependent
import ../../DPGraph/isomorphism/Iso.bend as Iso
import ../../DPGraph/admitted/Span.bend as Ends
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/signature/Index.bend as Index

# The fixed symbol and a matching original argument determine this inventory's
# declaration identity. General formulas still use the complete literal bag.
def same_targets(+f: Declarations.Declaration, +g: Declarations.Declaration,
    +i: Arity.Arrows(f), +j: Arity.Arrows(g),
    group_path: {Classifier.group(f) == Classifier.group(g) : Nat},
    target_path: {Classifier.evaluate(f,i) == Classifier.evaluate(g,j) : Shape.Edge}) ->
    {f == g : Declarations.Declaration}:
  Equal.trans(Declarations.Declaration,f,Classifier.classify(Classifier.group(f),Classifier.evaluate(f,i)),g,
    Equal.sym(Declarations.Declaration,Classifier.classify(Classifier.group(f),Classifier.evaluate(f,i)),f,Classifier.classifies(f,i)),
    Equal.trans(Declarations.Declaration,Classifier.classify(Classifier.group(f),Classifier.evaluate(f,i)),Classifier.classify(Classifier.group(f),Classifier.evaluate(g,j)),g,
      Equal.cong(Shape.Edge,Declarations.Declaration,e => Classifier.classify(Classifier.group(f),e),Classifier.evaluate(f,i),Classifier.evaluate(g,j),target_path),
      Equal.trans(Declarations.Declaration,Classifier.classify(Classifier.group(f),Classifier.evaluate(g,j)),Classifier.classify(Classifier.group(g),Classifier.evaluate(g,j)),g,
        Equal.cong(Nat,Declarations.Declaration,n => Classifier.classify(n,Classifier.evaluate(g,j)),Classifier.group(f),Classifier.group(g),group_path),
        Classifier.classifies(g,j))))

def related(+f: Declarations.Declaration, +g: Declarations.Declaration,
    +i: Vertex.Box<Arity.Arrows(f)>, +j: Vertex.Box<Arity.Arrows(g)>,
    -relation: Iso.Code<Vertex.Box<Arity.Arrows(f)>,Vertex.Box<Arity.Arrows(g)>>,
    group_path: {Classifier.group(f) == Classifier.group(g) : Nat},
    rel: Iso.Rel<Unit,Vertex.Box<Shape.Edge>,Vertex.Box<Arity.Arrows(f)>,Vertex.Box<Arity.Arrows(g)>,
      Source.span(Declarations.Declaration,Shape.Edge,Arity.Arrows,Classifier.evaluate,f),Source.span(Declarations.Declaration,Shape.Edge,Arity.Arrows,Classifier.evaluate,g),relation,i,j>) ->
    {f == g : Declarations.Declaration}:
  match rel:
    case Iso.Rel{core,Ends.Ends{source,target}}:
      same_targets(f,g,Vertex.unbox(Arity.Arrows(f),i),Vertex.unbox(Arity.Arrows(g),j),group_path,
        Equal.cong(Vertex.Box<Shape.Edge>,Shape.Edge,Vertex.unbox(Shape.Edge),
          Vertex.Box{Classifier.evaluate(f,Vertex.unbox(Arity.Arrows(f),i))},Vertex.Box{Classifier.evaluate(g,Vertex.unbox(Arity.Arrows(g),j))},target))

def matched(+f: Declarations.Declaration, +g: Declarations.Declaration,
    -relation: Iso.Code<Vertex.Box<Arity.Arrows(f)>,Vertex.Box<Arity.Arrows(g)>>,
    group_path: {Classifier.group(f) == Classifier.group(g) : Nat},
    result: Iso.PairAt(Unit,Vertex.Box<Shape.Edge>,Vertex.Box<Arity.Arrows(f)>,Vertex.Box<Arity.Arrows(g)>,
      Source.span(Declarations.Declaration,Shape.Edge,Arity.Arrows,Classifier.evaluate,f),Source.span(Declarations.Declaration,Shape.Edge,Arity.Arrows,Classifier.evaluate,g),relation,
      Vertex.Box{Classifier.first(f)},Vertex.Box{Classifier.first(f)})) -> {f == g : Declarations.Declaration}:
  match result:
    case (j,(j2,(first,second))):
      related(f,g,Vertex.Box{Classifier.first(f)},j,relation,group_path,first)

def of_bags(+f: Declarations.Declaration, +g: Declarations.Declaration,
    group_path: {Classifier.group(f) == Classifier.group(g) : Nat},
    bags: Source.SameArguments(Declarations.Declaration,Shape.Edge,Arity.Arrows,Classifier.evaluate,f,g)) -> {f == g : Declarations.Declaration}:
  match bags:
    case Iso.Iso{relation,forth,back,out,into}:
      matched(f,g,relation,group_path,forth(Vertex.Box{Classifier.first(f)},Vertex.Box{Classifier.first(f)}))

def at(+f: Declarations.Declaration, +g: Declarations.Declaration,
    choice: Decision.Decision<Classifier.group(f),Classifier.group(g)>,
    antecedent: LiteralKey.Antecedent(Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Declarations.declaration,Classifier.evaluate,f,g)) ->
    {f == g : Declarations.Declaration}:
  match choice:
    case Decision.Same{path}: of_bags(f,g,path,antecedent(Index.ZeroIndex{}))
    case Decision.Different{refute}:
      Logic.absurd({f == g : Declarations.Declaration},refute(Equal.cong(Meta.Symbol(),Nat,Classifier.symbol_group,Arity.symbol(f),Arity.symbol(g),antecedent(Index.NextIndex{Index.ZeroIndex{}}))))

# [proof->req~formalcd-metamodel-self-instance~1]
# [proof->req~predicate-key~1]
def separated() -> LiteralKey.Separated(Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Declarations.declaration,Classifier.evaluate):
  f => g => antecedent => at(f,g,Decision.decide(Classifier.group(f),Classifier.group(g)),antecedent)
