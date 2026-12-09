import Base
import ../semantic/Function.bend as Fn

# A semantic observation retains both actual returned values. Its equality
# certificates refer to the fixed callbacks; they never choose a new view.
type At<-X: Data,-Y: Data,-relation: @+a: Y -> @+b: Y -> Type,-first: X -> Y,-second: X -> Y,-x: X> is Type:
  At{+left: Y,+right: Y,+left_at: {left == first(x) : Y},+right_at: {right == second(x) : Y},proof: relation(left,right)}

def Same(-X: Data,-Y: Data,-relation: @+a: Y -> @+b: Y -> Type,first: Fn.Code<X,Y>,second: Fn.Code<X,Y>) -> Type:
  match first second:
    case Fn.Code{f} Fn.Code{g}: @+x: X -> At<X,Y,relation,f,g,x>

def refl_at(-X: Data,-Y: Data,-relation: @+a: Y -> @+b: Y -> Type,-f: X -> Y,-x: X,
    refl: @+y: Y -> relation(y,y),observed: &y: Y -> {y == f(x) : Y}) -> At<X,Y,relation,f,f,x>:
  match observed:
    case (y,same):
      +y: Y = y
      +same: {y == f(x) : Y} = same
      At{y,y,same,same,refl(y)}

def refl(-X: Data,-Y: Data,-relation: @+a: Y -> @+b: Y -> Type,+code: Fn.Code<X,Y>,
    refl: @+y: Y -> relation(y,y),live: Fn.Realizes(X,Y,code)) -> Same(X,Y,relation,code,code):
  match code:
    case Fn.Code{f}: x => refl_at(X,Y,relation,f,x,refl,live(x))

def sym_at(-X: Data,-Y: Data,-relation: @+a: Y -> @+b: Y -> Type,-f: X -> Y,-g: X -> Y,-x: X,
    sym: @+a: Y -> @+b: Y -> relation(a,b) -> relation(b,a),given: At<X,Y,relation,f,g,x>) -> At<X,Y,relation,g,f,x>:
  match given:
    case At{a,b,ha,hb,same}: At{b,a,hb,ha,sym(a,b,same)}

def sym(-X: Data,-Y: Data,-relation: @+a: Y -> @+b: Y -> Type,+first: Fn.Code<X,Y>,+second: Fn.Code<X,Y>,
    sym: @+a: Y -> @+b: Y -> relation(a,b) -> relation(b,a),given: Same(X,Y,relation,first,second)) -> Same(X,Y,relation,second,first):
  match first second:
    case Fn.Code{f} Fn.Code{g}: x => sym_at(X,Y,relation,f,g,x,sym,given(x))

def replace_left(-Y: Data,-relation: @+a: Y -> @+b: Y -> Type,-a: Y,-b: Y,-c: Y,same: {a == b : Y}) -> relation(b,c) -> relation(a,c):
  %same : relation(_,c) -> relation(a,c)
  proof => proof

def trans_at(-X: Data,-Y: Data,-relation: @+a: Y -> @+b: Y -> Type,-f: X -> Y,-g: X -> Y,-h: X -> Y,-x: X,
    trans: @+a: Y -> @+b: Y -> @+c: Y -> relation(a,b) -> relation(b,c) -> relation(a,c),
    first: At<X,Y,relation,f,g,x>,second: At<X,Y,relation,g,h,x>) -> At<X,Y,relation,f,h,x>:
  match first:
    case At{a,b,ha,hb,ab}:
      match second:
        case At{b2,c,hb2,hc,bc}:
          At{a,c,ha,hc,trans(a,b,c,ab,replace_left(Y,relation,b,b2,c,
            Equal.trans(Y,b,g(x),b2,hb,Equal.sym(Y,b2,g(x),hb2)),bc))}

def trans(-X: Data,-Y: Data,-relation: @+a: Y -> @+b: Y -> Type,+first: Fn.Code<X,Y>,+second: Fn.Code<X,Y>,+third: Fn.Code<X,Y>,
    trans: @+a: Y -> @+b: Y -> @+c: Y -> relation(a,b) -> relation(b,c) -> relation(a,c),
    ab: Same(X,Y,relation,first,second),bc: Same(X,Y,relation,second,third)) -> Same(X,Y,relation,first,third):
  match first second third:
    case Fn.Code{f} Fn.Code{g} Fn.Code{h}: x => trans_at(X,Y,relation,f,g,h,x,trans,ab(x),bc(x))

def raw_at(-X: Data,-Y: Data,-relation: @+a: Y -> @+b: Y -> Type,-f: X -> Y,-g: X -> Y,-x: X,
    refl: @+y: Y -> relation(y,y),same: {f(x) == g(x) : Y},observed: &y: Y -> {y == f(x) : Y}) -> At<X,Y,relation,f,g,x>:
  match observed:
    case (y,at):
      +y: Y = y
      +at: {y == f(x) : Y} = at
      At{y,y,at,Equal.trans(Y,y,f(x),g(x),at,same),refl(y)}

def of_raw(-X: Data,-Y: Data,-relation: @+a: Y -> @+b: Y -> Type,+first: Fn.Code<X,Y>,+second: Fn.Code<X,Y>,
    refl: @+y: Y -> relation(y,y),same: Fn.Same(X,Y,first,second),live: Fn.Realizes(X,Y,first)) -> Same(X,Y,relation,first,second):
  match first second:
    case Fn.Code{f} Fn.Code{g}: x => raw_at(X,Y,relation,f,g,x,refl,same(x),live(x))

def restrict_at(-W: Data,-X: Data,-Y: Data,-relation: @+a: Y -> @+b: Y -> Type,-map: W -> X,-f: X -> Y,-g: X -> Y,
    -w: W,+x: X,+at: {x == map(w) : X},same: At<X,Y,relation,f,g,x>) -> At<W,Y,relation,w => f(map(w)),w => g(map(w)),w>:
  match same:
    case At{a,b,ha,hb,proof}:
      At{a,b,Equal.trans(Y,a,f(x),f(map(w)),ha,Equal.cong(X,Y,f,x,map(w),at)),
        Equal.trans(Y,b,g(x),g(map(w)),hb,Equal.cong(X,Y,g,x,map(w),at)),proof}

def restrict_step(-W: Data,-X: Data,-Y: Data,-relation: @+a: Y -> @+b: Y -> Type,-map: W -> X,-f: X -> Y,-g: X -> Y,
    -w: W,observed: &x: X -> {x == map(w) : X},same: @+x: X -> At<X,Y,relation,f,g,x>) -> At<W,Y,relation,w => f(map(w)),w => g(map(w)),w>:
  match observed:
    case (x,at):
      +x: X = x
      restrict_at(W,X,Y,relation,map,f,g,w,x,at,same(x))

def restrict(-W: Data,-X: Data,-Y: Data,-relation: @+a: Y -> @+b: Y -> Type,+map: Fn.Code<W,X>,+first: Fn.Code<X,Y>,+second: Fn.Code<X,Y>,
    live: Fn.Realizes(W,X,map),same: Same(X,Y,relation,first,second)) -> Same(W,Y,relation,Fn.compose(W,X,Y,map,first),Fn.compose(W,X,Y,map,second)):
  match map first second:
    case Fn.Code{m} Fn.Code{f} Fn.Code{g}: w => restrict_step(W,X,Y,relation,m,f,g,w,live(w),same)
