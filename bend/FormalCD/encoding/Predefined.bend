import Base
import ../reification/Subset.bend as Subset
import ../reification/Reserved.bend as Reserved
import ../reification/Classification.bend as Classification
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/referent/Image.bend as Image

def pick(-Id: Data, -H: Data, label: Id -> H, +a: Metadata.Annotation<Id>,
    admitted: {Classification.annotated(Id,a) == True{} : Bool}) -> H:
  match a:
    case Metadata.NoPredefined{}: Logic.absurd(H,Logic.false_true(admitted))
    case Metadata.Predefined{i}: label(i)

def name(-V: Data, -Id: Data, -H: Data, annotations: V -> Metadata.Annotation<Id>, label: Id -> H,
    x: Subset.Member<V,v => Classification.annotated(Id,annotations(v))>) -> H:
  match x:
    case Subset.Member{v,admitted}: pick(Id,H,label,annotations(v),admitted)

# The exact image label chooses the registry's string identity, including aliases.
# [impl->req~formalcd-metamodel-realization~1]
def action(-V: Data, -E: Data, -Id: Data, -H: Data, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>) ->
    Fn.Code<Vertex.Box<Subset.Carrier(V,Classification.predefined(V,E,Id,metadata))>,Vertex.Box<H>>:
  match metadata image:
    case Metadata.Code{cn,mn,Fn.Code{p},mode} Image.Code{Fn.Code{label},referent,representative}:
      Fn.Code{x => Vertex.Box{name(V,Id,H,p,label,Vertex.unbox(Subset.Member<V,v => Classification.annotated(Id,p(v))>,x))}}

# Rewriting the observed annotation computes the same fixed label action.
def pick_some(-Id: Data, -H: Data, -label: Id -> H, +i: Id, -a: Metadata.Annotation<Id>,
    same: {Metadata.Predefined{i} == a : Metadata.Annotation<Id>}) ->
    @+admitted: {Classification.annotated(Id,a) == True{} : Bool} -> {pick(Id,H,label,a,admitted) == label(i) : H}:
  %same : @+admitted: {Classification.annotated(Id,_) == True{} : Bool} -> {pick(Id,H,label,_,admitted) == label(i) : H}
  admitted => {==}

def label_finish(-Id: Data, -H: Data, -label: Id -> H, -i: Id, -expected: H,
    same: {expected == label(i) : H}, result: Fn.RealizationAt(Id,H,Fn.Code{label},i)) -> &h: H -> {h == expected : H}:
  match result:
    case (h,observed): (h,Equal.trans(H,h,label(i),expected,observed,Equal.sym(H,expected,label(i),same)))

def name_selected(-V: Data, -Id: Data, -H: Data, -p: V -> Metadata.Annotation<Id>, -label: Id -> H, -v: V,
    live: Fn.Realizes(Id,H,Fn.Code{label}), +admitted: {Classification.annotated(Id,p(v)) == True{} : Bool},
    +a: Metadata.Annotation<Id>, +same: {a == p(v) : Metadata.Annotation<Id>}) ->
    &h: H -> {h == name(V,Id,H,p,label,Subset.Member{v,admitted}) : H}:
  match a:
    case Metadata.NoPredefined{}:
      Logic.absurd(&h: H -> {h == name(V,Id,H,p,label,Subset.Member{v,admitted}) : H},
        Logic.false_true(Equal.trans(Bool,False{},Classification.annotated(Id,p(v)),True{},
          Equal.cong(Metadata.Annotation<Id>,Bool,Classification.annotated(Id),Metadata.NoPredefined{},p(v),same),admitted)))
    case Metadata.Predefined{i}:
      label_finish(Id,H,label,i,name(V,Id,H,p,label,Subset.Member{v,admitted}),pick_some(Id,H,label,i,p(v),same)(admitted),live(i))

def name_observed(-V: Data, -Id: Data, -H: Data, -p: V -> Metadata.Annotation<Id>, -label: Id -> H, -v: V,
    live: Fn.Realizes(Id,H,Fn.Code{label}), +admitted: {Classification.annotated(Id,p(v)) == True{} : Bool},
    result: Fn.RealizationAt(V,Metadata.Annotation<Id>,Fn.Code{p},v)) ->
    &h: H -> {h == name(V,Id,H,p,label,Subset.Member{v,admitted}) : H}:
  match result:
    case (a,same): name_selected(V,Id,H,p,label,v,live,admitted,a,same)

def names_live(-V: Data, -Id: Data, -H: Data, -p: V -> Metadata.Annotation<Id>, -label: Id -> H,
    annotations: Fn.Realizes(V,Metadata.Annotation<Id>,Fn.Code{p}), labels: Fn.Realizes(Id,H,Fn.Code{label}),
    +x: Subset.Member<V,v => Classification.annotated(Id,p(v))>) ->
    &h: H -> {h == name(V,Id,H,p,label,x) : H}:
  match x:
    case Subset.Member{v,admitted}: name_observed(V,Id,H,p,label,v,labels,admitted,annotations(v))

def Canonical(-V: Data, -E: Data, -Id: Data, -H: Data, metadata: Metadata.Code<V,E,Id>, image: Image.Code<Id,Name.Name,H>,
    -v: V, -admitted: Fn.At(V,Bool,Classification.predefined(V,E,Id,metadata),v,True{})) -> Type:
  match metadata image:
    case Metadata.Code{Fn.Code{cn},mn,Fn.Code{p},mode} Image.Code{Fn.Code{label},Fn.Code{referent},representative}:
      Name.Same(cn(v),referent(name(V,Id,H,p,label,Subset.make(V,Fn.Code{x => Classification.annotated(Id,p(x))},v,admitted))))

# The actual output text is the source's canonical class name. Registry aliases
# may share this text; no identifier is selected by comparing display names.
# [proof->req~formalcd-naming~1]
def canonical_at(-V: Data, -E: Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>,
    naming: Metadata.Naming<V,E,Id,registry,metadata>, +v: V, +i: Id,
    +annotation: Metadata.PredefinedAt(V,E,Id,metadata,v,i),
    pair: Image.Factors<Id,Name.Name,H,Reserved.names(Id,registry),image,i,i>,
    admitted: Fn.At(V,Bool,Classification.predefined(V,E,Id,metadata),v,True{})) ->
    Canonical(V,E,Id,H,metadata,image,v,admitted):
  match registry metadata image:
    case Metadata.Registry{Fn.Code{reserved},kind} Metadata.Code{Fn.Code{cn},mn,Fn.Code{p},mode} Image.Code{Fn.Code{label},Fn.Code{referent},representative}:
      match pair:
        case Image.Factors{factor,unused}:
          +admitted: {True{} == Classification.annotated(Id,p(v)) : Bool} = admitted
          Equal.trans(String,Name.text(cn(v)),Name.text(reserved(i)),
            Name.text(referent(name(V,Id,H,p,label,Subset.make(V,Fn.Code{x => Classification.annotated(Id,p(x))},v,admitted)))),
            Metadata.canonical(V,E,Id,Metadata.Registry{Fn.Code{reserved},kind},Metadata.Code{Fn.Code{cn},mn,Fn.Code{p},mode},naming,v,i,annotation),
            Equal.sym(String,Name.text(referent(name(V,Id,H,p,label,Subset.make(V,Fn.Code{x => Classification.annotated(Id,p(x))},v,admitted)))),Name.text(reserved(i)),
              Equal.cong(Name.Name,String,Name.text,referent(name(V,Id,H,p,label,Subset.make(V,Fn.Code{x => Classification.annotated(Id,p(x))},v,admitted))),reserved(i),
                Equal.trans(Name.Name,referent(name(V,Id,H,p,label,Subset.make(V,Fn.Code{x => Classification.annotated(Id,p(x))},v,admitted))),referent(label(i)),reserved(i),
                  Equal.cong(H,Name.Name,referent,name(V,Id,H,p,label,Subset.make(V,Fn.Code{x => Classification.annotated(Id,p(x))},v,admitted)),label(i),
                    pick_some(Id,H,label,i,p(v),Equal.sym(Metadata.Annotation<Id>,p(v),Metadata.Predefined{i},annotation))(Equal.sym(Bool,True{},Classification.annotated(Id,p(v)),admitted))),factor))))
