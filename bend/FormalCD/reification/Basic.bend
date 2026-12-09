import Base
import ./Tags.bend as Tags
import ./Subset.bend as Subset
import ../structure/Name.bend as Name
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/inclusion/Ambient.bend as Ambient
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/semantic/Fixture.bend as Logic

# Classifier is the disjoint union of the original Class and Map values.
type Classifier<-V: Data, -E: Data> is Data:
  Class{+value: V}
  Map{+value: E}

def classifier(-V: Data, -E: Data, -F: Data, -S: Data, x: Classifier<V,E>) -> Tags.Object<V,E,F,S>:
  match x:
    case Class{v}: Tags.Vertex{v}
    case Map{e}: Tags.Arrow{e}

# [proof->req~formalcd-metamodel-realization~1]
def classifier_injective(-V: Data, -E: Data, -F: Data, -S: Data, +x: Classifier<V,E>, +y: Classifier<V,E>,
    same: {classifier(V,E,F,S,x) == classifier(V,E,F,S,y) : Tags.Object<V,E,F,S>}) -> {x == y : Classifier<V,E>}:
  match x y:
    case Class{v} Class{w}:
      Equal.cong(V,Classifier<V,E>,x => Class{x},v,w,Tags.vertex_injective(V,E,F,S,v,w,same))
    case Map{e} Map{f}:
      Equal.cong(E,Classifier<V,E>,x => Map{x},e,f,Tags.arrow_injective(V,E,F,S,e,f,same))
    case Class{v} Map{e}:
      Logic.absurd({Class{v} == Map{e} : Classifier<V,E>},Tags.vertex_arrow_disjoint(V,E,F,S,v,e,same))
    case Map{e} Class{v}:
      Logic.absurd({Map{e} == Class{v} : Classifier<V,E>},Tags.vertex_arrow_disjoint(V,E,F,S,v,e,
        Equal.sym(Tags.Object<V,E,F,S>,Tags.Arrow{e},Tags.Vertex{v},same)))

def classifiers(-V: Data, -E: Data, -F: Data, -S: Data) -> Vertex.Code<Tags.Object<V,E,F,S>>:
  Vertex.Code{Classifier<V,E>,Fn.Code{classifier(V,E,F,S)}}

# [proof->req~setmap-semantic-graph~1]
def classifiers_valid(-V: Data, -E: Data, -F: Data, -S: Data) -> Vertex.Valid(Tags.Object<V,E,F,S>,classifiers(V,E,F,S)):
  Vertex.valid(Classifier<V,E>,Tags.Object<V,E,F,S>,Fn.Code{classifier(V,E,F,S)},
    (x => (classifier(V,E,F,S,x),{==}),x => y => same => classifier_injective(V,E,F,S,x,y,same)))

# A subclass projects to its original carrier and then uses the same ambient tag.
def subset(-A: Data, -U: Data, +predicate: Fn.Code<A,Bool>, embedding: Fn.Code<A,U>) -> Vertex.Code<U>:
  Vertex.Code{Subset.Carrier(A,predicate),Fn.compose(Subset.Carrier(A,predicate),A,U,Fn.Code{Subset.underlying(A,predicate)},embedding)}

def subset_injective(-A: Data, -U: Data, +predicate: Fn.Code<A,Bool>, +embedding: Fn.Code<A,U>,
    injective: Ambient.Injective(A,U,embedding), +x: Subset.Carrier(A,predicate), +y: Subset.Carrier(A,predicate),
    same: Ambient.Equal(Subset.Carrier(A,predicate),Subset.Carrier(A,predicate),U,
      Fn.compose(Subset.Carrier(A,predicate),A,U,Fn.Code{Subset.underlying(A,predicate)},embedding),
      Fn.compose(Subset.Carrier(A,predicate),A,U,Fn.Code{Subset.underlying(A,predicate)},embedding),x,y)) ->
    {x == y : Subset.Carrier(A,predicate)}:
  match embedding:
    case Fn.Code{e}:
      Subset.projection_injective(A,predicate,x,y,injective(Subset.underlying(A,predicate,x),Subset.underlying(A,predicate,y),same))

# [proof->req~setmap-semantic-graph~1]
def subset_valid(-A: Data, -U: Data, +predicate: Fn.Code<A,Bool>, +embedding: Fn.Code<A,U>,
                 valid: Ambient.Valid(A,U,embedding)) -> Vertex.Valid(U,subset(A,U,predicate,embedding)):
  match valid:
    case (live,injective):
      Vertex.valid(Subset.Carrier(A,predicate),U,Fn.compose(Subset.Carrier(A,predicate),A,U,Fn.Code{Subset.underlying(A,predicate)},embedding),
        (Fn.realize_compose(Subset.Carrier(A,predicate),A,U,Fn.Code{Subset.underlying(A,predicate)},embedding,x => (Subset.underlying(A,predicate,x),{==}),live),
         x => y => same => subset_injective(A,U,predicate,embedding,injective,x,y,same)))

# [impl->req~formalcd-metamodel-realization~1]
def classes(-V: Data, -E: Data, -F: Data, -S: Data) -> Vertex.Code<Tags.Object<V,E,F,S>>:
  Vertex.Code{V,Fn.Code{Tags.vertex(V,E,F,S)}}

# [proof->req~setmap-semantic-graph~1]
def classes_valid(-V: Data, -E: Data, -F: Data, -S: Data) -> Vertex.Valid(Tags.Object<V,E,F,S>,classes(V,E,F,S)):
  Vertex.valid(V,Tags.Object<V,E,F,S>,Fn.Code{Tags.vertex(V,E,F,S)},Tags.vertex_valid(V,E,F,S))

# [impl->req~formalcd-metamodel-realization~1]
def maps(-V: Data, -E: Data, -F: Data, -S: Data) -> Vertex.Code<Tags.Object<V,E,F,S>>:
  Vertex.Code{E,Fn.Code{Tags.arrow(V,E,F,S)}}

# [proof->req~setmap-semantic-graph~1]
def maps_valid(-V: Data, -E: Data, -F: Data, -S: Data) -> Vertex.Valid(Tags.Object<V,E,F,S>,maps(V,E,F,S)):
  Vertex.valid(E,Tags.Object<V,E,F,S>,Fn.Code{Tags.arrow(V,E,F,S)},Tags.arrow_valid(V,E,F,S))

# [impl->req~formalcd-metamodel-realization~1]
def formulas(-V: Data, -E: Data, -F: Data, -S: Data) -> Vertex.Code<Tags.Object<V,E,F,S>>:
  Vertex.Code{F,Fn.Code{Tags.formula(V,E,F,S)}}

# [proof->req~setmap-semantic-graph~1]
def formulas_valid(-V: Data, -E: Data, -F: Data, -S: Data) -> Vertex.Valid(Tags.Object<V,E,F,S>,formulas(V,E,F,S)):
  Vertex.valid(F,Tags.Object<V,E,F,S>,Fn.Code{Tags.formula(V,E,F,S)},Tags.formula_valid(V,E,F,S))

# [impl->req~formalcd-metamodel-realization~1]
def symbols(-V: Data, -E: Data, -F: Data, -S: Data) -> Vertex.Code<Tags.Object<V,E,F,S>>:
  Vertex.Code{S,Fn.Code{Tags.symbol(V,E,F,S)}}

# [proof->req~setmap-semantic-graph~1]
def symbols_valid(-V: Data, -E: Data, -F: Data, -S: Data) -> Vertex.Valid(Tags.Object<V,E,F,S>,symbols(V,E,F,S)):
  Vertex.valid(S,Tags.Object<V,E,F,S>,Fn.Code{Tags.symbol(V,E,F,S)},Tags.symbol_valid(V,E,F,S))

# [impl->req~formalcd-metamodel-realization~1]
def strings(-V: Data, -E: Data, -F: Data, -S: Data) -> Vertex.Code<Tags.Object<V,E,F,S>>:
  Vertex.Code{Name.Name,Fn.Code{Tags.text(V,E,F,S)}}

# [proof->req~setmap-semantic-graph~1]
def strings_valid(-V: Data, -E: Data, -F: Data, -S: Data) -> Vertex.Valid(Tags.Object<V,E,F,S>,strings(V,E,F,S)):
  Vertex.valid(Name.Name,Tags.Object<V,E,F,S>,Fn.Code{Tags.text(V,E,F,S)},Tags.text_valid(V,E,F,S))

# The union witness preserves the same ambient object.
# [proof->req~predicate-cover~1]
def classifiers_cover(-V: Data, -E: Data, -F: Data, -S: Data, +x: Classifier<V,E>) ->
    Either<(&v: V -> {classifier(V,E,F,S,x) == Tags.Vertex{v} : Tags.Object<V,E,F,S>}),
           (&e: E -> {classifier(V,E,F,S,x) == Tags.Arrow{e} : Tags.Object<V,E,F,S>})>:
  match x:
    case Class{v}: Inl{(v,{==})}
    case Map{e}: Inr{(e,{==})}

# [proof->req~formalcd-metamodel-realization~1]
def subset_identity(-A: Data, -U: Data, +predicate: Fn.Code<A,Bool>, +embedding: Fn.Code<A,U>,
    +x: Subset.Carrier(A,predicate)) ->
    Ambient.Equal(Subset.Carrier(A,predicate),A,U,
      Fn.compose(Subset.Carrier(A,predicate),A,U,Fn.Code{Subset.underlying(A,predicate)},embedding),embedding,x,Subset.underlying(A,predicate,x)):
  match embedding:
    case Fn.Code{e}: {==}
