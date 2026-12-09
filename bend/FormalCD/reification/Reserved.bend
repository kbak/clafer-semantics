import Base
import ./Tags.bend as Tags
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/referent/Image.bend as Image
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/inclusion/Ambient.bend as Ambient

def names(-Id: Data, registry: Metadata.Registry<Id>) -> Fn.Code<Id,Name.Name>:
  match registry:
    case Metadata.Registry{names,kinds}: names

# All registry names, not merely names of realized identifiers. Image identities
# collapse duplicate names while keeping the exact range and original witnesses.
# [impl->req~formalcd-metamodel-realization~1]
def vertex(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, -H: Data, +image: Image.Code<Id,Name.Name,H>) -> Vertex.Code<Tags.Object<V,E,F,S>>:
  Vertex.Code{H,Fn.compose(H,Name.Name,Tags.Object<V,E,F,S>,Image.referent(Id,Name.Name,H,image),Fn.Code{Tags.text(V,E,F,S)})}

def injective(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, -H: Data, +image: Image.Code<Id,Name.Name,H>,
    distinct: Image.Injective(H,Name.Name,Image.referent(Id,Name.Name,H,image)), +x: H, +y: H,
    same: Ambient.Equal(H,H,Tags.Object<V,E,F,S>,
      Fn.compose(H,Name.Name,Tags.Object<V,E,F,S>,Image.referent(Id,Name.Name,H,image),Fn.Code{Tags.text(V,E,F,S)}),
      Fn.compose(H,Name.Name,Tags.Object<V,E,F,S>,Image.referent(Id,Name.Name,H,image),Fn.Code{Tags.text(V,E,F,S)}),x,y)) -> {x == y : H}:
  match image:
    case Image.Code{label,Fn.Code{value},representative}:
      distinct(x,y,Tags.text_reflect(V,E,F,S,value(x),value(y),same))

# [proof->req~setmap-semantic-graph~1]
def valid(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, -H: Data,
          +registry: Metadata.Registry<Id>, +image: Image.Code<Id,Name.Name,H>,
          proof: Image.Valid<Id,Name.Name,H,names(Id,registry),image>) -> Vertex.Valid(Tags.Object<V,E,F,S>,vertex(V,E,F,S,Id,H,image)):
  match proof:
    case Image.Valid{labels,referents,representatives,factor,distinct,section}:
      Vertex.valid(H,Tags.Object<V,E,F,S>,
        Fn.compose(H,Name.Name,Tags.Object<V,E,F,S>,Image.referent(Id,Name.Name,H,image),Fn.Code{Tags.text(V,E,F,S)}),
        (Fn.realize_compose(H,Name.Name,Tags.Object<V,E,F,S>,Image.referent(Id,Name.Name,H,image),Fn.Code{Tags.text(V,E,F,S)},referents,n => (Tags.TextValue{n},{==})),
         x => y => same => injective(V,E,F,S,Id,H,image,distinct,x,y,same)))

# Native range exactness retains a live original identifier in the reverse direction.
def HasName(-Id: Data, -H: Data, registry: Metadata.Registry<Id>, image: Image.Code<Id,Name.Name,H>, -i: Id, -h: H) -> Data:
  match registry image:
    case Metadata.Registry{Fn.Code{n},kind} Image.Code{label,Fn.Code{r},representative}:
      {r(h) == n(i) : Name.Name}

def all_at(-Id: Data, -H: Data, +registry: Metadata.Registry<Id>, +image: Image.Code<Id,Name.Name,H>, -i: Id,
    factors: Image.Factors<Id,Name.Name,H,names(Id,registry),image,i,i>,
    labels: Image.Images<Id,H,Image.label(Id,Name.Name,H,image),i,i>) -> &h: H -> HasName(Id,H,registry,image,i,h):
  match registry image:
    case Metadata.Registry{Fn.Code{n},kind} Image.Code{Fn.Code{l},Fn.Code{r},representative}:
      match factors labels:
        case Image.Factors{factor,unused} Image.Images{h,other,same,unused_same}:
          (h,Equal.trans(Name.Name,r(h),r(l(i)),n(i),Equal.cong(H,Name.Name,r,h,l(i),Equal.sym(H,l(i),h,same)),factor))

# [proof->req~formalcd-metamodel-realization~1]
def all_names(-Id: Data, -H: Data, +registry: Metadata.Registry<Id>, +image: Image.Code<Id,Name.Name,H>,
    proof: Image.Valid<Id,Name.Name,H,names(Id,registry),image>, +i: Id) -> &h: H -> HasName(Id,H,registry,image,i,h):
  match proof:
    case Image.Valid{labels,referents,representatives,factor,distinct,section}:
      all_at(Id,H,registry,image,i,factor(i,i),labels(i,i))

def only_at(-Id: Data, -H: Data, +registry: Metadata.Registry<Id>, +image: Image.Code<Id,Name.Name,H>, -h: H, -i: Id,
    same: Image.EqAt(Id,H,Image.label(Id,Name.Name,H,image),i,h),
    factors: Image.Factors<Id,Name.Name,H,names(Id,registry),image,i,i>) -> HasName(Id,H,registry,image,i,h):
  match registry image:
    case Metadata.Registry{Fn.Code{n},kind} Image.Code{Fn.Code{l},Fn.Code{r},representative}:
      match factors:
        case Image.Factors{factor,unused}:
          Equal.trans(Name.Name,r(h),r(l(i)),n(i),Equal.cong(H,Name.Name,r,h,l(i),Equal.sym(H,l(i),h,same)),factor)

def only_from(-Id: Data, -H: Data, +registry: Metadata.Registry<Id>, +image: Image.Code<Id,Name.Name,H>, -h: H,
    factor: Image.FactorPair(Id,Name.Name,H,names(Id,registry),image), +i: Id,
    same: Image.EqAt(Id,H,Image.label(Id,Name.Name,H,image),i,h)) -> &i: Id -> HasName(Id,H,registry,image,i,h):
  (i,only_at(Id,H,registry,image,h,i,same,factor(i,i)))

def only_selected(-Id: Data, -H: Data, +registry: Metadata.Registry<Id>, +image: Image.Code<Id,Name.Name,H>, -h: H,
    factor: Image.FactorPair(Id,Name.Name,H,names(Id,registry),image),
    selected: &i: Id -> Image.EqAt(Id,H,Image.label(Id,Name.Name,H,image),i,h)) -> &i: Id -> HasName(Id,H,registry,image,i,h):
  match selected:
    case (i,same): only_from(Id,H,registry,image,h,factor,i,same)

# [proof->req~formalcd-metamodel-realization~1]
def only_names(-Id: Data, -H: Data, +registry: Metadata.Registry<Id>, +image: Image.Code<Id,Name.Name,H>,
    proof: Image.Valid<Id,Name.Name,H,names(Id,registry),image>, +h: H) -> &i: Id -> HasName(Id,H,registry,image,i,h):
  match proof:
    case Image.Valid{labels,referents,representatives,factor,distinct,section}:
      only_selected(Id,H,registry,image,h,factor,Image.surjective(Id,Name.Name,H,image,representatives,section)(h))

# [proof->req~formalcd-naming~1]
def duplicate_names(-Id: Data, -H: Data, +registry: Metadata.Registry<Id>, +image: Image.Code<Id,Name.Name,H>,
    proof: Image.Valid<Id,Name.Name,H,names(Id,registry),image>, +i: Id, +j: Id,
    same: Image.Same(Id,Name.Name,names(Id,registry),i,j)) -> Image.Same(Id,H,Image.label(Id,Name.Name,H,image),i,j):
  match proof:
    case Image.Valid{labels,referents,representatives,factor,distinct,section}:
      Image.same_backward(Id,Name.Name,H,names(Id,registry),image,labels,factor,distinct,i,j,same)

# Injection alone admits the subset but does not assert the right registry range.
# [proof->req~setmap-semantic-graph~1]
def admitted(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, -H: Data,
    +image: Image.Code<Id,Name.Name,H>, live: Ambient.Valid(H,Name.Name,Image.referent(Id,Name.Name,H,image))) ->
    Vertex.Valid(Tags.Object<V,E,F,S>,vertex(V,E,F,S,Id,H,image)):
  match image:
    case Image.Code{label,Fn.Code{value},representative}:
      match live:
        case (referents,distinct):
          Vertex.valid(H,Tags.Object<V,E,F,S>,
            Fn.compose(H,Name.Name,Tags.Object<V,E,F,S>,Image.referent(Id,Name.Name,H,image),Fn.Code{Tags.text(V,E,F,S)}),
            (Fn.realize_compose(H,Name.Name,Tags.Object<V,E,F,S>,Image.referent(Id,Name.Name,H,image),Fn.Code{Tags.text(V,E,F,S)},referents,n => (Tags.TextValue{n},{==})),
             x => y => same => injective(V,E,F,S,Id,H,image,distinct,x,y,same)))
