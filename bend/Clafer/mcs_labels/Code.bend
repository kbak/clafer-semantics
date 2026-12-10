import Base
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../FormalCD/structure/Name.bend as Name

# SoSyM §6.2.3/Table 8. Referents and names are independent descriptions.
# V and E are original role identities, not string or referent quotients.
# [impl->req~clafer-mcs-disciplines~1]
type Code<-V: Data,-E: Data,-ClassRef: Data,-MapRef: Data> is Data:
  Code{+class_referent: Fn.Code<V,ClassRef>,+map_referent: Fn.Code<E,MapRef>,
       +class_name: Fn.Code<V,Name.Name>,+map_name: Fn.Code<E,Name.Name>}

def class_referents(-V: Data,-E: Data,-ClassRef: Data,-MapRef: Data,code: Code<V,E,ClassRef,MapRef>) -> Fn.Code<V,ClassRef>:
  match code:
    case Code{cr,mr,cn,mn}: cr

def map_referents(-V: Data,-E: Data,-ClassRef: Data,-MapRef: Data,code: Code<V,E,ClassRef,MapRef>) -> Fn.Code<E,MapRef>:
  match code:
    case Code{cr,mr,cn,mn}: mr

def class_names(-V: Data,-E: Data,-ClassRef: Data,-MapRef: Data,code: Code<V,E,ClassRef,MapRef>) -> Fn.Code<V,Name.Name>:
  match code:
    case Code{cr,mr,cn,mn}: cn

def map_names(-V: Data,-E: Data,-ClassRef: Data,-MapRef: Data,code: Code<V,E,ClassRef,MapRef>) -> Fn.Code<E,Name.Name>:
  match code:
    case Code{cr,mr,cn,mn}: mn

# [impl->req~clafer-mcs-metamodel~1]
def Role(V: Data,E: Data) -> Data:
  Either<&2,&2,V,E>

def is_map(-V: Data,-E: Data,role: Role(V,E)) -> Bool:
  match role:
    case Inl{v}: False{}
    case Inr{e}: True{}

type Covered<-V: Data,-E: Data,-role: Role(V,E)> is Type:
  ClassCase{+value: V,same: {role == Inl{value} : Role(V,E)}}
  MapCase{+value: E,same: {role == Inr{value} : Role(V,E)}}

# [proof->req~clafer-mcs-metamodel~1]
def role_cover(-V: Data,-E: Data,+role: Role(V,E)) -> Covered<V,E,role>:
  match role:
    case Inl{v}: ClassCase{v,{==}}
    case Inr{e}: MapCase{e,{==}}

# [proof->req~clafer-mcs-metamodel~1]
def role_disjoint(-V: Data,-E: Data,+v: V,+e: E,equal: {Inl{v} == Inr{e} : Role(V,E)}) -> Empty:
  Logic.false_true(Equal.cong(Role(V,E),Bool,is_map(V,E),Inl{v},Inr{e},equal))

def label_value(-V: Data,-E: Data,cn: V -> Name.Name,mn: E -> Name.Name,role: Role(V,E)) -> Name.Name:
  match role:
    case Inl{v}: cn(v)
    case Inr{e}: mn(e)

def labels(-V: Data,-E: Data,-ClassRef: Data,-MapRef: Data,code: Code<V,E,ClassRef,MapRef>) -> Fn.Code<Role(V,E),Name.Name>:
  match code:
    case Code{cr,mr,Fn.Code{cn},Fn.Code{mn}}:
      Fn.Code{label_value(V,E,cn,mn)}

# Branch projections retain the original name function and its exact observation.
# [proof->req~clafer-mcs-disciplines~1]
def class_label(-V: Data,-E: Data,-ClassRef: Data,-MapRef: Data,+code: Code<V,E,ClassRef,MapRef>,+v: V,+name: Name.Name,
    observed: Fn.At(V,Name.Name,class_names(V,E,ClassRef,MapRef,code),v,name)) ->
    Fn.At(Role(V,E),Name.Name,labels(V,E,ClassRef,MapRef,code),Inl{v},name):
  match code:
    case Code{cr,mr,Fn.Code{cn},Fn.Code{mn}}: observed

# [proof->req~clafer-mcs-disciplines~1]
def map_label(-V: Data,-E: Data,-ClassRef: Data,-MapRef: Data,+code: Code<V,E,ClassRef,MapRef>,+e: E,+name: Name.Name,
    observed: Fn.At(E,Name.Name,map_names(V,E,ClassRef,MapRef,code),e,name)) ->
    Fn.At(Role(V,E),Name.Name,labels(V,E,ClassRef,MapRef,code),Inr{e},name):
  match code:
    case Code{cr,mr,Fn.Code{cn},Fn.Code{mn}}: observed

def label_realize(-V: Data,-E: Data,-cn: V -> Name.Name,-mn: E -> Name.Name,
    classes: Fn.Realizes(V,Name.Name,Fn.Code{cn}),maps: Fn.Realizes(E,Name.Name,Fn.Code{mn}),+role: Role(V,E)) ->
    &name: Name.Name -> {name == label_value(V,E,cn,mn,role) : Name.Name}:
  match role:
    case Inl{v}: classes(v)
    case Inr{e}: maps(e)

# Live execution uses only the name branch selected by the original role.
def live(-V: Data,-E: Data,-ClassRef: Data,-MapRef: Data,+code: Code<V,E,ClassRef,MapRef>,
    classes: Fn.Realizes(V,Name.Name,class_names(V,E,ClassRef,MapRef,code)),
    maps: Fn.Realizes(E,Name.Name,map_names(V,E,ClassRef,MapRef,code))) ->
    Fn.Realizes(Role(V,E),Name.Name,labels(V,E,ClassRef,MapRef,code)):
  match code:
    case Code{cr,mr,Fn.Code{cn},Fn.Code{mn}}:
      role => label_realize(V,E,cn,mn,classes,maps,role)
