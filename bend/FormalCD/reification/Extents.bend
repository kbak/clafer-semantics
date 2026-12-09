import Base
import ../../DPGraph/inclusion/Ambient.bend as Ambient
import ./Tags.bend as Tags
import ./Basic.bend as Basic
import ./Classification.bend as Classification
import ./Reserved.bend as Reserved
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../metamodel/Shape.bend as Shape
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/referent/Image.bend as Image
import ../../DPGraph/ambient/Vertex.bend as Vertex

# SoSyM Figure 21c: the actual node identities and their admitted ambient carriers.
# Subclasses project through their original carrier; they retain the ambient tag.

# [impl->req~formalcd-metamodel-realization~1]
def vertex(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, -H: Data, +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, node: Shape.Node) -> Vertex.Code<Tags.Object<V,E,F,S>>:
  match node:
    case Shape.Classifier{}: Basic.classifiers(V,E,F,S)
    case Shape.Class{}: Basic.classes(V,E,F,S)
    case Shape.Map{}: Basic.maps(V,E,F,S)
    case Shape.Formula{}: Basic.formulas(V,E,F,S)
    case Shape.Signature{}: Basic.symbols(V,E,F,S)
    case Shape.StringClass{}: Basic.strings(V,E,F,S)
    case Shape.Incl{}: Basic.subset(E,Tags.Object<V,E,F,S>,Classification.inclusions(V,E,Id,metadata),Fn.Code{Tags.arrow(V,E,F,S)})
    case Shape.Predef{}: Basic.subset(V,Tags.Object<V,E,F,S>,Classification.predefined(V,E,Id,metadata),Fn.Code{Tags.vertex(V,E,F,S)})
    case Shape.Sing{}: Basic.subset(V,Tags.Object<V,E,F,S>,Classification.singles(V,E,Id,registry,metadata),Fn.Code{Tags.vertex(V,E,F,S)})
    case Shape.Dom{}: Basic.subset(V,Tags.Object<V,E,F,S>,Classification.domains(V,E,Id,registry,metadata),Fn.Code{Tags.vertex(V,E,F,S)})
    case Shape.PredefStr{}: Reserved.vertex(V,E,F,S,Id,H,image)

# [proof->req~setmap-semantic-graph~1]
def valid(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, -H: Data, +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>,
    exact: Image.Valid<Id,Name.Name,H,Reserved.names(Id,registry),image>, +node: Shape.Node) ->
    Vertex.Valid(Tags.Object<V,E,F,S>,vertex(V,E,F,S,Id,H,registry,metadata,image,node)):
  match node:
    case Shape.Classifier{}: Basic.classifiers_valid(V,E,F,S)
    case Shape.Class{}: Basic.classes_valid(V,E,F,S)
    case Shape.Map{}: Basic.maps_valid(V,E,F,S)
    case Shape.Formula{}: Basic.formulas_valid(V,E,F,S)
    case Shape.Signature{}: Basic.symbols_valid(V,E,F,S)
    case Shape.StringClass{}: Basic.strings_valid(V,E,F,S)
    case Shape.Incl{}: Basic.subset_valid(E,Tags.Object<V,E,F,S>,Classification.inclusions(V,E,Id,metadata),Fn.Code{Tags.arrow(V,E,F,S)},Tags.arrow_valid(V,E,F,S))
    case Shape.Predef{}: Basic.subset_valid(V,Tags.Object<V,E,F,S>,Classification.predefined(V,E,Id,metadata),Fn.Code{Tags.vertex(V,E,F,S)},Tags.vertex_valid(V,E,F,S))
    case Shape.Sing{}: Basic.subset_valid(V,Tags.Object<V,E,F,S>,Classification.singles(V,E,Id,registry,metadata),Fn.Code{Tags.vertex(V,E,F,S)},Tags.vertex_valid(V,E,F,S))
    case Shape.Dom{}: Basic.subset_valid(V,Tags.Object<V,E,F,S>,Classification.domains(V,E,Id,registry,metadata),Fn.Code{Tags.vertex(V,E,F,S)},Tags.vertex_valid(V,E,F,S))
    case Shape.PredefStr{}: Reserved.valid(V,E,F,S,Id,H,registry,image,exact)

# [proof->req~setmap-semantic-graph~1]
def admitted(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, -H: Data, +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>,
    image_admitted: Ambient.Valid(H,Name.Name,Image.referent(Id,Name.Name,H,image)), +node: Shape.Node) ->
    Vertex.Valid(Tags.Object<V,E,F,S>,vertex(V,E,F,S,Id,H,registry,metadata,image,node)):
  match node:
    case Shape.Classifier{}: Basic.classifiers_valid(V,E,F,S)
    case Shape.Class{}: Basic.classes_valid(V,E,F,S)
    case Shape.Map{}: Basic.maps_valid(V,E,F,S)
    case Shape.Formula{}: Basic.formulas_valid(V,E,F,S)
    case Shape.Signature{}: Basic.symbols_valid(V,E,F,S)
    case Shape.StringClass{}: Basic.strings_valid(V,E,F,S)
    case Shape.Incl{}: Basic.subset_valid(E,Tags.Object<V,E,F,S>,Classification.inclusions(V,E,Id,metadata),Fn.Code{Tags.arrow(V,E,F,S)},Tags.arrow_valid(V,E,F,S))
    case Shape.Predef{}: Basic.subset_valid(V,Tags.Object<V,E,F,S>,Classification.predefined(V,E,Id,metadata),Fn.Code{Tags.vertex(V,E,F,S)},Tags.vertex_valid(V,E,F,S))
    case Shape.Sing{}: Basic.subset_valid(V,Tags.Object<V,E,F,S>,Classification.singles(V,E,Id,registry,metadata),Fn.Code{Tags.vertex(V,E,F,S)},Tags.vertex_valid(V,E,F,S))
    case Shape.Dom{}: Basic.subset_valid(V,Tags.Object<V,E,F,S>,Classification.domains(V,E,Id,registry,metadata),Fn.Code{Tags.vertex(V,E,F,S)},Tags.vertex_valid(V,E,F,S))
    case Shape.PredefStr{}: Reserved.admitted(V,E,F,S,Id,H,image,image_admitted)
