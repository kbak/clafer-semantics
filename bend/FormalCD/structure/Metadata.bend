import Base
import ./Name.bend as Name
import ../../DPGraph/semantic/Function.bend as Fn

# SoSyM §6.1.1–3/Figure 21: registry identity is distinct from a name and
# introduces no concrete primitive domain or compulsory registry occurrence.
# [impl->req~formalcd-structure~1]
type PredefinedKind is Data:
  Singleton{}
  Primitive{}

type Registry<-Id: Data> is Data:
  Registry{name: Fn.Code<Id,Name.Name>, kind: Fn.Code<Id,PredefinedKind>}

type Annotation<-Id: Data> is Data:
  NoPredefined{}
  Predefined{+identifier: Id}

type Mode is Data:
  Ordinary{}
  Bag{}
  Inclusion{}

# [impl->req~formalcd-structure~1]
type Code<-V: Data, -E: Data, -Id: Data> is Data:
  Code{class_name: Fn.Code<V,Name.Name>, map_name: Fn.Code<E,Name.Name>,
       predefined: Fn.Code<V,Annotation<Id>>, mode: Fn.Code<E,Mode>}

def class_names(-V: Data, -E: Data, -Id: Data, code: Code<V,E,Id>) -> Fn.Code<V,Name.Name>:
  match code:
    case Code{names,maps,predefined,mode}: names

def map_names(-V: Data, -E: Data, -Id: Data, code: Code<V,E,Id>) -> Fn.Code<E,Name.Name>:
  match code:
    case Code{names,maps,predefined,mode}: maps

def annotations(-V: Data, -E: Data, -Id: Data, code: Code<V,E,Id>) -> Fn.Code<V,Annotation<Id>>:
  match code:
    case Code{names,maps,predefined,mode}: predefined

def modes(-V: Data, -E: Data, -Id: Data, code: Code<V,E,Id>) -> Fn.Code<E,Mode>:
  match code:
    case Code{names,maps,predefined,mode}: mode

def ReservedAt(-Id: Data, registry: Registry<Id>, -name: Name.Name, -i: Id) -> Data:
  match registry:
    case Registry{Fn.Code{names},kinds}: Name.Same(names(i),name)

# [impl->req~formalcd-naming~1]
def Reserved(-Id: Data, +registry: Registry<Id>, name: Name.Name) -> Type:
  &i: Id -> ReservedAt(Id,registry,name,i)

def PredefinedAt(-V: Data, -E: Data, -Id: Data, code: Code<V,E,Id>, -v: V, -i: Id) -> Data:
  match code:
    case Code{names,maps,Fn.Code{predefined},mode}: {predefined(v) == Predefined{i} : Annotation<Id>}

def UserAt(-V: Data, -E: Data, -Id: Data, code: Code<V,E,Id>, -v: V) -> Data:
  match code:
    case Code{names,maps,Fn.Code{predefined},mode}: {predefined(v) == NoPredefined{} : Annotation<Id>}

def ModeAt(-V: Data, -E: Data, -Id: Data, code: Code<V,E,Id>, -e: E, -expected: Mode) -> Data:
  match code:
    case Code{names,maps,predefined,Fn.Code{mode}}: {mode(e) == expected : Mode}

def CanonicalAt(-V: Data, -E: Data, -Id: Data, registry: Registry<Id>, code: Code<V,E,Id>, -v: V, -i: Id) -> Data:
  match registry code:
    case Registry{Fn.Code{reserved},kinds} Code{Fn.Code{names},maps,predefined,mode}: Name.Same(names(v),reserved(i))

def UnreservedAt(-V: Data, -E: Data, -Id: Data, registry: Registry<Id>, code: Code<V,E,Id>, -v: V, -i: Id) -> Data:
  match registry code:
    case Registry{Fn.Code{reserved},kinds} Code{Fn.Code{names},maps,predefined,mode}: Name.Same(reserved(i),names(v))

def InclusionNameAt(-V: Data, -E: Data, -Id: Data, code: Code<V,E,Id>, -e: E) -> Data:
  match code:
    case Code{names,Fn.Code{maps},predefined,mode}: Name.Same(maps(e),Name.inclusion())

# These four obligations add neither global name injectivity nor acyclicity.
# [impl->req~formalcd-naming~1]
type Naming<-V: Data, -E: Data, -Id: Data, -registry: Registry<Id>, -code: Code<V,E,Id>> is Type:
  Naming{
    predefined_name: @+v: V -> @+i: Id -> PredefinedAt(V,E,Id,code,v,i) -> CanonicalAt(V,E,Id,registry,code,v,i),
    user_name: @+v: V -> UserAt(V,E,Id,code,v) -> @+i: Id -> UnreservedAt(V,E,Id,registry,code,v,i) -> Empty,
    unique_predefined: @+v: V -> @+w: V -> @+i: Id -> PredefinedAt(V,E,Id,code,v,i) -> PredefinedAt(V,E,Id,code,w,i) -> {v == w : V},
    inclusion_name: @+e: E -> ModeAt(V,E,Id,code,e,Inclusion{}) -> InclusionNameAt(V,E,Id,code,e)}

# [proof->req~formalcd-naming~1]
def canonical(-V: Data, -E: Data, -Id: Data, -registry: Registry<Id>, -code: Code<V,E,Id>,
              naming: Naming<V,E,Id,registry,code>, +v: V, +i: Id, h: PredefinedAt(V,E,Id,code,v,i)) -> CanonicalAt(V,E,Id,registry,code,v,i):
  match naming:
    case Naming{predefined,user,unique,inclusion}: predefined(v,i,h)

# [proof->req~formalcd-naming~1]
def unreserved(-V: Data, -E: Data, -Id: Data, -registry: Registry<Id>, -code: Code<V,E,Id>,
               naming: Naming<V,E,Id,registry,code>, +v: V, h: UserAt(V,E,Id,code,v), +i: Id, eq: UnreservedAt(V,E,Id,registry,code,v,i)) -> Empty:
  match naming:
    case Naming{predefined,user,unique,inclusion}: user(v,h,i,eq)

# [proof->req~formalcd-naming~1]
def unique(-V: Data, -E: Data, -Id: Data, -registry: Registry<Id>, -code: Code<V,E,Id>,
           naming: Naming<V,E,Id,registry,code>, +v: V, +w: V, +i: Id, hv: PredefinedAt(V,E,Id,code,v,i), hw: PredefinedAt(V,E,Id,code,w,i)) -> {v == w : V}:
  match naming:
    case Naming{predefined,user,unique,inclusion}: unique(v,w,i,hv,hw)

# [proof->req~formalcd-naming~1]
def inclusion_named(-V: Data, -E: Data, -Id: Data, -registry: Registry<Id>, -code: Code<V,E,Id>,
                    naming: Naming<V,E,Id,registry,code>, +e: E, h: ModeAt(V,E,Id,code,e,Inclusion{})) -> InclusionNameAt(V,E,Id,code,e):
  match naming:
    case Naming{predefined,user,unique,inclusion}: inclusion(e,h)

# Live observation is representation evidence, independent of naming validity.
# The description remains the same even when its class/default names are invalid.
def RegistryLive(-Id: Data, registry: Registry<Id>) -> Type:
  match registry:
    case Registry{name,kind}: Fn.Realizes(Id,Name.Name,name) & Fn.Realizes(Id,PredefinedKind,kind)

def Live(-V: Data, -E: Data, -Id: Data, code: Code<V,E,Id>) -> Type:
  match code:
    case Code{names,maps,predefined,mode}:
      (Fn.Realizes(V,Name.Name,names) & Fn.Realizes(E,Name.Name,maps)) &
      (Fn.Realizes(V,Annotation<Id>,predefined) & Fn.Realizes(E,Mode,mode))

# [proof->req~formalcd-structure~1]
def observe_class(-V: Data, -E: Data, -Id: Data, +code: Code<V,E,Id>, live: Live(V,E,Id,code), +v: V) -> Name.Name:
  match code:
    case Code{names,maps,predefined,mode}:
      match live:
        case ((rn,rm),(rp,rd)): Fn.observe(V,Name.Name,names,v,rn)

# [proof->req~formalcd-structure~1]
def observe_map(-V: Data, -E: Data, -Id: Data, +code: Code<V,E,Id>, live: Live(V,E,Id,code), +e: E) -> Name.Name:
  match code:
    case Code{names,maps,predefined,mode}:
      match live:
        case ((rn,rm),(rp,rd)): Fn.observe(E,Name.Name,maps,e,rm)
