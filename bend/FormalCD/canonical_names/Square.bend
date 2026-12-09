import Base
import ./Context.bend as Source
import ./Packet.bend as SourcePacket
import ../disciplines/NameContext.bend as Context
import ../disciplines/Name.bend as Law
import ../disciplines/NamePacket.bend as Packet
import ../reification/Tags.bend as Tags
import ../reification/Membership.bend as Membership
import ../reification/Classification.bend as Classification
import ../reification/Subset.bend as Subset
import ../reification/Reserved.bend as Reserved
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/referent/Image.bend as Image
import ../metamodel/Shape.bend as Shape
import ../encoding/Actions.bend as Actions
import ../encoding/Functions.bend as Functions
import ../encoding/Predefined.bend as Predefined
import ../encoding/Live.bend as Live
import ../encoding/Admission.bend as Admission
import ../reification/Basic.bend as Basic
import ../reification/Extents.bend as Extents
import ../reification/Names.bend as Names
import ../disciplines/NameSquare.bend as Square
import ./FunctionPath.bend as Path
import ../../DPGraph/admitted/Span.bend as Ends

def left(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>) -> Fn.Code<Vertex.Carrier(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{})),Vertex.Carrier(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.StringClass{}))>:
  Fn.compose(Vertex.Carrier(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{})),Vertex.Carrier(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Classifier{})),Vertex.Carrier(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.StringClass{})),Fn.compose(Vertex.Carrier(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{})),Vertex.Carrier(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Class{})),Vertex.Carrier(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Classifier{})),Fn.Code{Actions.subset_in(V,Classification.predefined(V,E,Id,metadata))},Fn.Code{Actions.class_in(V,E)}),Functions.boxed(Basic.Classifier<V,E>,Name.Name,Functions.names(V,E,Id,metadata)))

def right(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>) -> Fn.Code<Vertex.Carrier(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{})),Vertex.Carrier(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.StringClass{}))>:
  Fn.compose(Vertex.Carrier(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{})),Vertex.Carrier(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.PredefStr{})),Vertex.Carrier(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.StringClass{})),Predefined.action(V,E,Id,H,metadata,image),Functions.boxed(H,Name.Name,Image.referent(Id,Name.Name,H,image)))

def equal_live(-a: Name.Name, -b: Name.Name, same: Name.Same(a,b),
    first: &x: Name.Name -> {x == a : Name.Name}, second: &y: Name.Name -> {y == b : Name.Name}) -> {a == b : Name.Name}:
  match first:
    case (x,xa):
      match second:
        case (y,yb):
          +xa: {x == a : Name.Name} = xa
          +yb: {y == b : Name.Name} = yb
          Equal.trans(Name.Name,a,x,b,Equal.sym(Name.Name,x,a,xa),
            Equal.trans(Name.Name,x,y,b,Names.same_to_equal(x,y,
              Equal.trans(String,Name.text(x),Name.text(a),Name.text(y),Equal.cong(Name.Name,String,Name.text,x,a,xa),
                Equal.trans(String,Name.text(a),Name.text(b),Name.text(y),same,Equal.sym(String,Name.text(y),Name.text(b),Equal.cong(Name.Name,String,Name.text,y,b,yb))))),yb))

def point_index(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, naming: Metadata.Naming<V,E,Id,registry,metadata>, +x: Subset.Carrier(V,Classification.predefined(V,E,Id,metadata)), +i: Id,
    +annotation: Metadata.PredefinedAt(V,E,Id,metadata,Subset.underlying(V,Classification.predefined(V,E,Id,metadata),x),i),
    factors: Image.Factors<Id,Name.Name,H,Reserved.names(Id,registry),image,i,i>,
    class_live: Fn.Realizes(V,Name.Name,Metadata.class_names(V,E,Id,metadata)), reserved_live: Fn.Realizes(Id,Name.Name,Reserved.names(Id,registry))) -> Ends.EqAt(Vertex.Carrier(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{})),Vertex.Carrier(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{})),Vertex.Carrier(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.StringClass{})),left(V,E,F,S,Id,H,registry,metadata,image),right(V,E,F,S,Id,H,registry,metadata,image),Vertex.Box{x},Vertex.Box{x}):
  match registry metadata image:
    case Metadata.Registry{Fn.Code{reserved},kinds} Metadata.Code{Fn.Code{cn},Fn.Code{mn},Fn.Code{p},mode} Image.Code{Fn.Code{label},Fn.Code{referent},representative}:
      match x factors:
        case Subset.Member{v,admitted} Image.Factors{factor,unused}:
          Equal.cong(Name.Name,Vertex.Box<Name.Name>,n => Vertex.Box{n},cn(v),referent(Predefined.pick(Id,H,label,p(v),admitted)),
            Equal.trans(Name.Name,cn(v),reserved(i),referent(Predefined.pick(Id,H,label,p(v),admitted)),
              equal_live(cn(v),reserved(i),Metadata.canonical(V,E,Id,registry,metadata,naming,v,i,annotation),class_live(v),reserved_live(i)),
              Equal.sym(Name.Name,referent(Predefined.pick(Id,H,label,p(v),admitted)),reserved(i),
                Equal.trans(Name.Name,referent(Predefined.pick(Id,H,label,p(v),admitted)),referent(label(i)),reserved(i),
                  Equal.cong(H,Name.Name,referent,Predefined.pick(Id,H,label,p(v),admitted),label(i),
                    Predefined.pick_some(Id,H,label,i,p(v),Equal.sym(Metadata.Annotation<Id>,p(v),Metadata.Predefined{i},annotation))(admitted)),factor))))

def point_selected(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, naming: Metadata.Naming<V,E,Id,registry,metadata>,
    factor: Image.FactorPair(Id,Name.Name,H,Reserved.names(Id,registry),image), +x: Subset.Carrier(V,Classification.predefined(V,E,Id,metadata)),
    class_live: Fn.Realizes(V,Name.Name,Metadata.class_names(V,E,Id,metadata)), reserved_live: Fn.Realizes(Id,Name.Name,Reserved.names(Id,registry)),
    selected: &i: Id -> Metadata.PredefinedAt(V,E,Id,metadata,Subset.underlying(V,Classification.predefined(V,E,Id,metadata),x),i)) -> Ends.EqAt(Vertex.Carrier(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{})),Vertex.Carrier(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{})),Vertex.Carrier(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.StringClass{})),left(V,E,F,S,Id,H,registry,metadata,image),right(V,E,F,S,Id,H,registry,metadata,image),Vertex.Box{x},Vertex.Box{x}):
  match selected:
    case (i,annotation):
      +i: Id = i
      point_index(V,E,F,S,Id,H,registry,metadata,image,naming,x,i,annotation,factor(i,i),class_live,reserved_live)

def point(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, naming: Metadata.Naming<V,E,Id,registry,metadata>,
    valid: Image.Valid<Id,Name.Name,H,Reserved.names(Id,registry),image>,
    live: Fn.Realizes(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata)),
    class_live: Fn.Realizes(V,Name.Name,Metadata.class_names(V,E,Id,metadata)), reserved_live: Fn.Realizes(Id,Name.Name,Reserved.names(Id,registry)), +x: Vertex.Carrier(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{}))) ->
    Ends.EqAt(Vertex.Carrier(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{})),Vertex.Carrier(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{})),Vertex.Carrier(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.StringClass{})),left(V,E,F,S,Id,H,registry,metadata,image),right(V,E,F,S,Id,H,registry,metadata,image),x,x):
  match valid:
    case Image.Valid{labels,referents,representatives,factor,distinct,section}:
      match x:
        case Vertex.Box{x}: point_selected(V,E,F,S,Id,H,registry,metadata,image,naming,factor,x,class_live,reserved_live,Membership.predefined_index(V,E,Id,metadata,live,x))

# Independent affine resources describe the same fixed source metadata/image.
# No name-square or target-model evidence is an input.
type AgreementInputs<-V: Data, -E: Data, -Id: Data, -H: Data, -registry: Metadata.Registry<Id>, -metadata: Metadata.Code<V,E,Id>, -image: Image.Code<Id,Name.Name,H>> is Type:
  AgreementInputs{naming: Metadata.Naming<V,E,Id,registry,metadata>, image: Image.Valid<Id,Name.Name,H,Reserved.names(Id,registry),image>,
    annotations: Fn.Realizes(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata)),
    classes: Fn.Realizes(V,Name.Name,Metadata.class_names(V,E,Id,metadata)), reserved: Fn.Realizes(Id,Name.Name,Reserved.names(Id,registry))}

def agreement(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, inputs: AgreementInputs<V,E,Id,H,registry,metadata,image>) -> Fn.Same(Vertex.Carrier(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{})),Vertex.Carrier(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.StringClass{})),left(V,E,F,S,Id,H,registry,metadata,image),right(V,E,F,S,Id,H,registry,metadata,image)):
  match metadata image:
    case Metadata.Code{Fn.Code{cn},Fn.Code{mn},Fn.Code{p},mode} Image.Code{Fn.Code{label},Fn.Code{referent},representative}:
      match inputs:
        case AgreementInputs{naming,valid,annotations,classes,reserved}: x => point(V,E,F,S,Id,H,registry,metadata,image,naming,valid,annotations,classes,reserved,x)

type Inputs<-V: Data, -E: Data, -Id: Data, -H: Data, -registry: Metadata.Registry<Id>, -metadata: Metadata.Code<V,E,Id>, -image: Image.Code<Id,Name.Name,H>> is Type:
  Inputs{first: AgreementInputs<V,E,Id,H,registry,metadata,image>, second: AgreementInputs<V,E,Id,H,registry,metadata,image>,
    third: AgreementInputs<V,E,Id,H,registry,metadata,image>, fourth: AgreementInputs<V,E,Id,H,registry,metadata,image>,
    metadata1: Metadata.Live(V,E,Id,metadata), image1: Image.Valid<Id,Name.Name,H,Reserved.names(Id,registry),image>,
    metadata2: Metadata.Live(V,E,Id,metadata), image2: Image.Valid<Id,Name.Name,H,Reserved.names(Id,registry),image>}

# [proof->req~formalcd-metamodel-realization~1]
def restriction(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, inputs: Inputs<V,E,Id,H,registry,metadata,image>) -> Square.Restriction(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,Id,H,registry,metadata,image)):
  match inputs:
    case Inputs{first,second,third,fourth,metadata1,image1,metadata2,image2}:
      Path.trans(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.StringClass{}),Square.compose(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Classifier{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.StringClass{}),Square.compose(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Class{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Classifier{}),SourcePacket.function(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Class{}),Fn.Code{Actions.subset_in(V,Classification.predefined(V,E,Id,metadata))}),SourcePacket.function(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Class{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Classifier{}),Fn.Code{Actions.class_in(V,E)})),SourcePacket.function(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Classifier{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.StringClass{}),Functions.boxed(Basic.Classifier<V,E>,Name.Name,Functions.names(V,E,Id,metadata)))),SourcePacket.function(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.StringClass{}),Fn.compose(Vertex.Carrier(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{})),Vertex.Carrier(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Classifier{})),Vertex.Carrier(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.StringClass{})),Fn.compose(Vertex.Carrier(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{})),Vertex.Carrier(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Class{})),Vertex.Carrier(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Classifier{})),Fn.Code{Actions.subset_in(V,Classification.predefined(V,E,Id,metadata))},Fn.Code{Actions.class_in(V,E)}),Functions.boxed(Basic.Classifier<V,E>,Name.Name,Functions.names(V,E,Id,metadata)))),Square.compose(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.PredefStr{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.StringClass{}),SourcePacket.function(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.PredefStr{}),Predefined.action(V,E,Id,H,metadata,image)),SourcePacket.function(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.PredefStr{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.StringClass{}),Functions.boxed(H,Name.Name,Image.referent(Id,Name.Name,H,image)))),
        Path.three(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Class{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Classifier{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.StringClass{}),Fn.Code{Actions.subset_in(V,Classification.predefined(V,E,Id,metadata))},Fn.Code{Actions.class_in(V,E)},Functions.boxed(Basic.Classifier<V,E>,Name.Name,Functions.names(V,E,Id,metadata)),
          x => (Actions.subset_in(V,Classification.predefined(V,E,Id,metadata),x),{==}),
          x => (Actions.subset_in(V,Classification.predefined(V,E,Id,metadata),x),{==}),
          x => (Actions.class_in(V,E,Actions.subset_in(V,Classification.predefined(V,E,Id,metadata),x)),{==}),
          x => (Actions.class_in(V,E,Actions.subset_in(V,Classification.predefined(V,E,Id,metadata),x)),{==})),
        Path.trans(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.StringClass{}),SourcePacket.function(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.StringClass{}),Fn.compose(Vertex.Carrier(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{})),Vertex.Carrier(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Classifier{})),Vertex.Carrier(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.StringClass{})),Fn.compose(Vertex.Carrier(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{})),Vertex.Carrier(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Class{})),Vertex.Carrier(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Classifier{})),Fn.Code{Actions.subset_in(V,Classification.predefined(V,E,Id,metadata))},Fn.Code{Actions.class_in(V,E)}),Functions.boxed(Basic.Classifier<V,E>,Name.Name,Functions.names(V,E,Id,metadata)))),SourcePacket.function(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.StringClass{}),Fn.compose(Vertex.Carrier(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{})),Vertex.Carrier(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.PredefStr{})),Vertex.Carrier(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.StringClass{})),Predefined.action(V,E,Id,H,metadata,image),Functions.boxed(H,Name.Name,Image.referent(Id,Name.Name,H,image)))),Square.compose(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.PredefStr{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.StringClass{}),SourcePacket.function(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.PredefStr{}),Predefined.action(V,E,Id,H,metadata,image)),SourcePacket.function(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.PredefStr{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.StringClass{}),Functions.boxed(H,Name.Name,Image.referent(Id,Name.Name,H,image)))),
          Path.function_same(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.StringClass{}),left(V,E,F,S,Id,H,registry,metadata,image),right(V,E,F,S,Id,H,registry,metadata,image),agreement(V,E,F,S,Id,H,registry,metadata,image,first),agreement(V,E,F,S,Id,H,registry,metadata,image,second),agreement(V,E,F,S,Id,H,registry,metadata,image,third),agreement(V,E,F,S,Id,H,registry,metadata,image,fourth)),
          Path.symm(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.StringClass{}),Square.compose(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.PredefStr{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.StringClass{}),SourcePacket.function(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.PredefStr{}),Predefined.action(V,E,Id,H,metadata,image)),SourcePacket.function(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.PredefStr{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.StringClass{}),Functions.boxed(H,Name.Name,Image.referent(Id,Name.Name,H,image)))),SourcePacket.function(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.StringClass{}),Fn.compose(Vertex.Carrier(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{})),Vertex.Carrier(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.PredefStr{})),Vertex.Carrier(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.StringClass{})),Predefined.action(V,E,Id,H,metadata,image),Functions.boxed(H,Name.Name,Image.referent(Id,Name.Name,H,image)))),
            Path.function_comp(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.PredefStr{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.StringClass{}),Predefined.action(V,E,Id,H,metadata,image),Functions.boxed(H,Name.Name,Image.referent(Id,Name.Name,H,image)),
              Live.predefined_name(V,E,Id,H,metadata,image,metadata1,Admission.labels(Id,H,Reserved.names(Id,registry),image,image1)),
              Live.predefined_name(V,E,Id,H,metadata,image,metadata2,Admission.labels(Id,H,Reserved.names(Id,registry),image,image2))))))
