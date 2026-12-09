import Base
import ../semantic/Function.bend as Fn
import ../inclusion/Ambient.bend as Ambient

type Box<-A: Data> is Data:
  Box{+value: A}

def unbox(-A: Data, x: Box<A>) -> A:
  match x:
    case Box{a}:
      a

# SoSyM 6.1.1: a subset carrier retains a live embedding into one ambient type.
# [impl->req~setmap-semantic-graph~1]
type Code<-U: Data> is Data:
  Code{-carrier: Data, +embedding: Fn.Code<carrier,U>}

def Carrier(-U: Data, vertex: Code<U>) -> Data:
  match vertex:
    case Code{A,embedding}:
      Box<A>

def lift(-A: Data, -U: Data, embedding: Fn.Code<A,U>) -> Fn.Code<Box<A>,U>:
  match embedding:
    case Fn.Code{e}:
      Fn.Code{x => e(unbox(A,x))}

def embedding(-U: Data, +vertex: Code<U>) -> Fn.Code<Carrier(U,vertex),U>:
  match vertex:
    case Code{A,value}:
      lift(A,U,value)

def Valid(-U: Data, +vertex: Code<U>) -> Type:
  Ambient.Valid(Carrier(U,vertex),U,embedding(U,vertex))

def box_equal(-A: Data, +x: Box<A>, +y: Box<A>, same: {unbox(A,x) == unbox(A,y) : A}) -> {x == y : Box<A>}:
  match x y:
    case Box{a} Box{b}:
      Equal.cong(A,Box<A>,a => Box{a},a,b,same)

def valid(-A: Data, -U: Data, +code: Fn.Code<A,U>, validity: Ambient.Valid(A,U,code)) -> Valid(U,Code{A,code}):
  match code:
    case Fn.Code{e}:
      match validity:
        case (live,injective):
          (x => live(unbox(A,x)),x => y => same => box_equal(A,x,y,injective(unbox(A,x),unbox(A,y),same)))

def whole(-U: Data) -> Code<U>:
  Code{U,Fn.identity(U)}

def whole_valid(-U: Data) -> Valid(U,whole(U)):
  valid(U,U,Fn.identity(U),(Fn.realize_identity(U),x => y => same => same))

# SoSyM 6.1.1: subset equality fixes ambient identities, not merely cardinality.
# [impl->req~setmap-semantic-graph~1]
def Equal(-U: Data, +v: Code<U>, +w: Code<U>, -x: Carrier(U,v), -y: Carrier(U,w)) -> Data:
  Ambient.Equal(Carrier(U,v),Carrier(U,w),U,embedding(U,v),embedding(U,w),x,y)

def code_refl(-A: Data, -U: Data, +code: Fn.Code<A,U>, -x: A) -> Ambient.Equal(A,A,U,code,code,x,x):
  match code:
    case Fn.Code{e}:
      {==}

def code_sym(-A: Data, -B: Data, -U: Data, +first: Fn.Code<A,U>, +second: Fn.Code<B,U>, -x: A, -y: B,
    eq: Ambient.Equal(A,B,U,first,second,x,y)) -> Ambient.Equal(B,A,U,second,first,y,x):
  match first second:
    case Fn.Code{e} Fn.Code{f}:
      Equal.sym(U,e(x),f(y),eq)

def code_trans(-A: Data, -B: Data, -C: Data, -U: Data, +f: Fn.Code<A,U>, +g: Fn.Code<B,U>, +h: Fn.Code<C,U>, -x: A, -y: B, -z: C,
    first: Ambient.Equal(A,B,U,f,g,x,y), second: Ambient.Equal(B,C,U,g,h,y,z)) -> Ambient.Equal(A,C,U,f,h,x,z):
  match f g h:
    case Fn.Code{ff} Fn.Code{gg} Fn.Code{hh}:
      Equal.trans(U,ff(x),gg(y),hh(z),first,second)

def equal_refl(-U: Data, +v: Code<U>, -x: Carrier(U,v)) -> Equal(U,v,v,x,x):
  code_refl(Carrier(U,v),U,embedding(U,v),x)

def equal_sym(-U: Data, +v: Code<U>, +w: Code<U>, -x: Carrier(U,v), -y: Carrier(U,w), eq: Equal(U,v,w,x,y)) -> Equal(U,w,v,y,x):
  code_sym(Carrier(U,v),Carrier(U,w),U,embedding(U,v),embedding(U,w),x,y,eq)

def equal_trans(-U: Data, +v: Code<U>, +w: Code<U>, +z: Code<U>, -x: Carrier(U,v), -y: Carrier(U,w), -h: Carrier(U,z),
    first: Equal(U,v,w,x,y), second: Equal(U,w,z,y,h)) -> Equal(U,v,z,x,h):
  code_trans(Carrier(U,v),Carrier(U,w),Carrier(U,z),U,embedding(U,v),embedding(U,w),embedding(U,z),x,y,h,first,second)

def LiftAt(-U: Data, +v: Code<U>, +w: Code<U>, -x: Carrier(U,v)) -> Type:
  &y: Carrier(U,w) -> Equal(U,v,w,x,y)

def Subset(-U: Data, +v: Code<U>, +w: Code<U>) -> Type:
  @+x: Carrier(U,v) -> LiftAt(U,v,w,x)

def SameExtent(-U: Data, +v: Code<U>, +w: Code<U>) -> Type:
  Subset(U,v,w) & Subset(U,w,v)

# [proof->req~setmap-semantic-graph~1]
def refl(-U: Data, +v: Code<U>) -> SameExtent(U,v,v):
  (x => (x,equal_refl(U,v,x)),x => (x,equal_refl(U,v,x)))

# [proof->req~setmap-semantic-graph~1]
def symm(-U: Data, +v: Code<U>, +w: Code<U>, same: SameExtent(U,v,w)) -> SameExtent(U,w,v):
  match same:
    case (forth,back):
      (back,forth)

def compose_finish(-U: Data, +v: Code<U>, +w: Code<U>, +z: Code<U>, -x: Carrier(U,v), -y: Carrier(U,w),
    first: Equal(U,v,w,x,y), result: LiftAt(U,w,z,y)) -> LiftAt(U,v,z,x):
  match result:
    case (h,second):
      (h,equal_trans(U,v,w,z,x,y,h,first,second))

def compose_selected(-U: Data, +v: Code<U>, +w: Code<U>, +z: Code<U>, -x: Carrier(U,v),
    back: Subset(U,w,z), +y: Carrier(U,w), first: Equal(U,v,w,x,y)) -> LiftAt(U,v,z,x):
  compose_finish(U,v,w,z,x,y,first,back(y))

def compose_at(-U: Data, +v: Code<U>, +w: Code<U>, +z: Code<U>, -x: Carrier(U,v),
    back: Subset(U,w,z), result: LiftAt(U,v,w,x)) -> LiftAt(U,v,z,x):
  match result:
    case (y,first):
      compose_selected(U,v,w,z,x,back,y,first)

def subset_trans(-U: Data, +v: Code<U>, +w: Code<U>, +z: Code<U>,
    first: Subset(U,v,w), second: Subset(U,w,z)) -> Subset(U,v,z):
  x => compose_at(U,v,w,z,x,second,first(x))

# [proof->req~setmap-semantic-graph~1]
def trans(-U: Data, +v: Code<U>, +w: Code<U>, +z: Code<U>, first: SameExtent(U,v,w), second: SameExtent(U,w,z)) -> SameExtent(U,v,z):
  match first:
    case (forth,back):
      match second:
        case (forth2,back2):
          (subset_trans(U,v,w,z,forth,forth2),subset_trans(U,z,w,v,back2,back))

# The chosen image is forced by its ambient value when the target is admitted.
# [proof->req~setmap-semantic-graph~1]
def lift_unique(-U: Data, +v: Code<U>, +w: Code<U>, injective: Ambient.Injective(Carrier(U,w),U,embedding(U,w)),
    -x: Carrier(U,v), +y: Carrier(U,w), +z: Carrier(U,w), first: Equal(U,v,w,x,y), second: Equal(U,v,w,x,z)) -> {y == z : Carrier(U,w)}:
  injective(y,z,equal_trans(U,w,v,w,y,x,z,equal_sym(U,v,w,x,y,first),second))

# [proof->req~setmap-semantic-graph~1]
def roundtrip(-U: Data, +v: Code<U>, +w: Code<U>, injective: Ambient.Injective(Carrier(U,v),U,embedding(U,v)),
    +x: Carrier(U,v), -y: Carrier(U,w), +z: Carrier(U,v), first: Equal(U,v,w,x,y), second: Equal(U,w,v,y,z)) -> {x == z : Carrier(U,v)}:
  injective(x,z,equal_trans(U,v,w,v,x,y,z,first,second))

def Contains(-U: Data, +v: Code<U>, -u: U) -> Type:
  &x: Carrier(U,v) -> Ambient.Equal(Carrier(U,v),U,U,embedding(U,v),Fn.identity(U),x,u)

def contains_finish(-U: Data, +v: Code<U>, +w: Code<U>, -u: U, -x: Carrier(U,v),
    owned: Ambient.Equal(Carrier(U,v),U,U,embedding(U,v),Fn.identity(U),x,u), result: LiftAt(U,v,w,x)) -> Contains(U,w,u):
  match result:
    case (y,same):
      (y,code_trans(Carrier(U,w),Carrier(U,v),U,U,embedding(U,w),embedding(U,v),Fn.identity(U),y,x,u,equal_sym(U,v,w,x,y,same),owned))

def contains_selected(-U: Data, +v: Code<U>, +w: Code<U>, -u: U, subset: Subset(U,v,w), +x: Carrier(U,v),
    owned: Ambient.Equal(Carrier(U,v),U,U,embedding(U,v),Fn.identity(U),x,u)) -> Contains(U,w,u):
  contains_finish(U,v,w,u,x,owned,subset(x))

# [proof->req~setmap-semantic-graph~1]
def contains_forward(-U: Data, +v: Code<U>, +w: Code<U>, -u: U, subset: Subset(U,v,w), member: Contains(U,v,u)) -> Contains(U,w,u):
  match member:
    case (x,owned):
      contains_selected(U,v,w,u,subset,x,owned)

# Equal descriptors transport admission without equating distinct extents by fiat.
# [proof->req~setmap-semantic-graph~1]
def transport_valid(-U: Data, -v: Code<U>, +w: Code<U>, same: {v == w : Code<U>}, valid: Valid(U,v)) -> Valid(U,w):
  %same : Valid(U,_)
  valid
