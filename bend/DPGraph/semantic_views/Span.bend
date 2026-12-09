import Base
import ../semantic/Function.bend as Fn
import ../ambient/Vertex.bend as Vertex

type Ends<-U: Data> is Data:
  Ends{+source:U,+target:U}

# SoSyM B.1 Definitions 1–2: the semantic link carrier is fixed data.
# Support bookkeeping never changes this designated carrier.
# [impl->req~span-representation~1]
type Code<-U: Data> is Data:
  Code{-Head: Data,+endpoints: Fn.Code<Head,Ends<U>>}

def cast(-H: Data,-K: Data,+same: {H == K : Data},x: H) -> K:
  %same : _
  x

# Literal carrier equality and endpoint equality, not arbitrary link isomorphism.
# Head equality is an explicit path. No UIP or identity action of arbitrary
# same-type universe paths is assumed.
# [impl->req~span-representation~1]
def Same(-U: Data,first: Code<U>,second: Code<U>) -> Type:
  match first second:
    case Code{H,Fn.Code{f}} Code{K,Fn.Code{g}}:
      &same: {H == K : Data} -> @+x: H -> {f(x) == g(cast(H,K,same,x)) : Ends<U>}

# [proof->req~span-representation~1]
def refl(-U: Data,+span: Code<U>) -> Same(U,span,span):
  match span:
    case Code{H,Fn.Code{f}}: ({==},x => {==})

def cast_back(-H: Data,-K: Data,+same: {H == K : Data}) -> @+y: K ->
    {cast(H,K,same,cast(K,H,Equal.sym(Data,H,K,same),y)) == y : K}:
  %path@same : @+y: _ -> {cast(H,_,path,cast(_,H,Equal.sym(Data,H,_,path),y)) == y : _}
  y => {==}

# [proof->req~span-representation~1]
def sym(-U: Data,+first: Code<U>,+second: Code<U>,proof: Same(U,first,second)) -> Same(U,second,first):
  match first second:
    case Code{H,Fn.Code{f}} Code{K,Fn.Code{g}}:
      match proof:
        case (same,point):
          +same: {H == K : Data} = same
          (Equal.sym(Data,H,K,same), y =>
            Equal.sym(Ends<U>,f(cast(K,H,Equal.sym(Data,H,K,same),y)),g(y),
              Equal.trans(Ends<U>,f(cast(K,H,Equal.sym(Data,H,K,same),y)),g(cast(H,K,same,cast(K,H,Equal.sym(Data,H,K,same),y))),g(y),
                point(cast(K,H,Equal.sym(Data,H,K,same),y)),
                Equal.cong(K,Ends<U>,g,cast(H,K,same,cast(K,H,Equal.sym(Data,H,K,same),y)),y,cast_back(H,K,same,y)))))

def cast_trans(-H: Data,-K: Data,-L: Data,+first: {H == K : Data},+second: {K == L : Data},+x: H) ->
    {cast(K,L,second,cast(H,K,first,x)) == cast(H,L,Equal.trans(Data,H,K,L,first,second),x) : L}:
  %path@second : {cast(K,_,path,cast(H,K,first,x)) == cast(H,_,Equal.trans(Data,H,K,_,first,path),x) : _}
  {==}

# [proof->req~span-representation~1]
def trans(-U: Data,+first: Code<U>,+second: Code<U>,+third: Code<U>,
    ab: Same(U,first,second),bc: Same(U,second,third)) -> Same(U,first,third):
  match first second third:
    case Code{H,Fn.Code{f}} Code{K,Fn.Code{g}} Code{L,Fn.Code{h}}:
      match ab:
        case (e,left):
          match bc:
            case (d,right):
              +e: {H == K : Data} = e
              +d: {K == L : Data} = d
              (Equal.trans(Data,H,K,L,e,d),x =>
                Equal.trans(Ends<U>,f(x),h(cast(K,L,d,cast(H,K,e,x))),h(cast(H,L,Equal.trans(Data,H,K,L,e,d),x)),
                  Equal.trans(Ends<U>,f(x),g(cast(H,K,e,x)),h(cast(K,L,d,cast(H,K,e,x))),left(x),right(cast(H,K,e,x))),
                  Equal.cong(L,Ends<U>,h,cast(K,L,d,cast(H,K,e,x)),cast(H,L,Equal.trans(Data,H,K,L,e,d),x),cast_trans(H,K,L,e,d,x))))

# Boxing permits a live type projection without evaluating an erased type.
# The designated semantic carrier itself remains the original Head field.
def Head(-U: Data, code: Code<U>) -> Data:
  match code:
    case Code{H,ends}: Vertex.Box<H>

def endpoints(-U: Data, +code: Code<U>) -> Fn.Code<Head(U,code),Ends<U>>:
  match code:
    case Code{H,Fn.Code{ends}}: Fn.Code{x => ends(Vertex.unbox(H,x))}

def source(-U: Data, pair: Ends<U>) -> U:
  match pair:
    case Ends{s,t}: s

def target(-U: Data, pair: Ends<U>) -> U:
  match pair:
    case Ends{s,t}: t

def sources(-U: Data, +code: Code<U>) -> Fn.Code<Head(U,code),U>:
  Fn.compose(Head(U,code),Ends<U>,U,endpoints(U,code),Fn.Code{source(U)})

def targets(-U: Data, +code: Code<U>) -> Fn.Code<Head(U,code),U>:
  Fn.compose(Head(U,code),Ends<U>,U,endpoints(U,code),Fn.Code{target(U)})

def Live(-U: Data, +code: Code<U>) -> Type:
  Fn.Realizes(Head(U,code),Ends<U>,endpoints(U,code))

# [proof->req~span-representation~1]
def live(-U: Data, -H: Data, +ends: Fn.Code<H,Ends<U>>, realized: Fn.Realizes(H,Ends<U>,ends)) -> Live(U,Code{H,ends}):
  match ends:
    case Fn.Code{f}: x => realized(Vertex.unbox(H,x))

# An actual common head uses the reflexive carrier path and the given endpoint
# equation. This does not assert that every possible same-type path is reflexive.
# [proof->req~span-representation~1]
def same_head(-U: Data,-H: Data,+first: Fn.Code<H,Ends<U>>,+second: Fn.Code<H,Ends<U>>,same: Fn.Same(H,Ends<U>,first,second)) -> Same(U,Code{H,first},Code{H,second}):
  match first second:
    case Fn.Code{f} Fn.Code{g}: ({==},same)
