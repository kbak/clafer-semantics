import Base

# Pure mathematical functions: copyable descriptions and live totality evidence.
# Erased code alone is never accepted as an evaluated function.
type Code<-A: Data, -B: Data> is Data:
  Code{-run: A -> B}

def RealizationAt(-A: Data, -B: Data, code: Code<A,B>, x: A) -> Type:
  match code:
    case Code{f}:
      &y: B -> {y == f(x) : B}

def At(-A: Data, -B: Data, code: Code<A,B>, -x: A, -y: B) -> Type:
  match code:
    case Code{f}:
      {y == f(x) : B}

def Realizes(-A: Data, -B: Data, code: Code<A,B>) -> Type:
  @+x: A -> RealizationAt(A,B,code,x)

def Same(-A: Data, -B: Data, f: Code<A,B>, g: Code<A,B>) -> Type:
  match f g:
    case Code{ff} Code{gg}:
      @+x: A -> {ff(x) == gg(x) : B}

def identity(-A: Data) -> Code<A,A>:
  Code{x => x}

def compose(-A: Data, -B: Data, -C: Data, f: Code<A,B>, g: Code<B,C>) -> Code<A,C>:
  match f g:
    case Code{ff} Code{gg}:
      Code{x => gg(ff(x))}

def realize_identity(-A: Data) -> Realizes(A,A,identity(A)):
  x => (x,{==})

def realize_finish(-B: Data, -C: Data, -gg: B -> C, -fx: B, -y: B,
                   hy: {y == fx : B}, r: &z: C -> {z == gg(y) : C}) ->
    &z: C -> {z == gg(fx) : C}:
  match r:
    case (z,hz):
      (z,Equal.trans(C,z,gg(y),gg(fx),hz,Equal.cong(B,C,gg,y,fx,hy)))

def realize_step(-A: Data, -B: Data, -C: Data, -ff: A -> B, -gg: B -> C, -x: A,
                 rg: @+y: B -> (&z: C -> {z == gg(y) : C}),
                 r: &y: B -> {y == ff(x) : B}) -> &z: C -> {z == gg(ff(x)) : C}:
  match r:
    case (y,hy):
      realize_finish(B,C,gg,ff(x),y,hy,rg(y))

def realize_compose(-A: Data, -B: Data, -C: Data, +f: Code<A,B>, +g: Code<B,C>,
                    rf: Realizes(A,B,f), rg: Realizes(B,C,g)) -> Realizes(A,C,compose(A,B,C,f,g)):
  match f g:
    case Code{ff} Code{gg}:
      x => realize_step(A,B,C,ff,gg,x,rg,rf(x))

def refl(-A: Data, -B: Data, f: Code<A,B>) -> Same(A,B,f,f):
  match f:
    case Code{ff}:
      x => {==}

def sym(-A: Data, -B: Data, f: Code<A,B>, g: Code<A,B>, h: Same(A,B,f,g)) -> Same(A,B,g,f):
  match f g:
    case Code{ff} Code{gg}:
      x => Equal.sym(B,ff(x),gg(x),h(x))

def trans(-A: Data, -B: Data, f: Code<A,B>, g: Code<A,B>, h: Code<A,B>,
          fg: Same(A,B,f,g), gh: Same(A,B,g,h)) -> Same(A,B,f,h):
  match f g h:
    case Code{ff} Code{gg} Code{hh}:
      x => Equal.trans(B,ff(x),gg(x),hh(x),fg(x),gh(x))

def cong_step(-A: Data, -B: Data, -C: Data,
              -ff: A -> B, -ff2: A -> B, -gg: B -> C, -gg2: B -> C, -x: A,
              ef: {ff(x) == ff2(x) : B}, eg: @+y: B -> {gg(y) == gg2(y) : C},
              r: &y: B -> {y == ff(x) : B}) -> {gg(ff(x)) == gg2(ff2(x)) : C}:
  match r:
    case (y,hy):
      +eq: {y == ff(x) : B} = hy
      %eq : {gg(_) == gg2(ff2(x)) : C}
      Equal.trans(C,gg(y),gg2(y),gg2(ff2(x)),eg(y),
        Equal.cong(B,C,gg2,y,ff2(x),Equal.trans(B,y,ff(x),ff2(x),eq,ef)))

def compose_cong(-A: Data, -B: Data, -C: Data,
                 +f: Code<A,B>, +f2: Code<A,B>, +g: Code<B,C>, +g2: Code<B,C>,
                 rf: Realizes(A,B,f), ef: Same(A,B,f,f2), eg: Same(B,C,g,g2)) ->
    Same(A,C,compose(A,B,C,f,g),compose(A,B,C,f2,g2)):
  match f f2 g g2:
    case Code{ff} Code{ff2} Code{gg} Code{gg2}:
      x => cong_step(A,B,C,ff,ff2,gg,gg2,x,ef(x),eg,rf(x))

# Postcomposition needs no evaluation: congruence acts on each live equality.
def post_cong(-A: Data, -B: Data, -C: Data, +f: Code<A,B>, +g: Code<A,B>, +h: Code<B,C>,
              eq: Same(A,B,f,g)) -> Same(A,C,compose(A,B,C,f,h),compose(A,B,C,g,h)):
  match f g h:
    case Code{ff} Code{gg} Code{hh}:
      x => Equal.cong(B,C,hh,ff(x),gg(x),eq(x))

def read_value(-B: Data, -expected: B, r: &y: B -> {y == expected : B}) -> B:
  match r:
    case (y,eq):
      y

def observe(-A: Data, -B: Data, +code: Code<A,B>, +x: A, r: Realizes(A,B,code)) -> B:
  match code:
    case Code{f}:
      read_value(B,f(x),r(x))
