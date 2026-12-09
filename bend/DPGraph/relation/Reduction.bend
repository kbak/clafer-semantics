import Base
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw
import ../admitted/Span.bend as Span
import ../admitted/Pair.bend as Pair
import ./Relation.bend as Relation

# Reduction stores one live original-link witness, including its membership.
def Member(-A: Data, -B: Data, -L: Data, -P: L -> Type, q: Raw.Code<A,B,L>, p: Pair.LinkPair<A,B>) -> Type:
  match p:
    case Pair.LinkPair{a,b}:
      Span.Red(A,B,L,P,q,a,b)

def forward_code(-A: Data, -B: Data, -L: Data, q: Raw.Code<A,B,L>) -> Fn.Code<L,Pair.LinkPair<A,B>>:
  match q:
    case Raw.Code{Fn.Code{s},Fn.Code{t}}:
      Fn.Code{x => Pair.LinkPair{s(x),t(x)}}

def forward_at(-A: Data, -B: Data, -L: Data, -P: L -> Type, +q: Raw.Code<A,B,L>, +x: L, member: P(x),
               source: Fn.RealizationAt(L,A,Raw.source(A,B,L,q),x), target: Fn.RealizationAt(L,B,Raw.target(A,B,L,q),x)) ->
    Span.Element<Pair.LinkPair<A,B>,p => Member(A,B,L,P,q,p)>:
  match q:
    case Raw.Code{Fn.Code{s},Fn.Code{t}}:
      match source:
        case (a,hs):
          match target:
            case (b,ht):
              Span.Element{Pair.LinkPair{a,b},(x,(member,(Equal.sym(A,a,s(x),hs),Equal.sym(B,b,t(x),ht))))}

# The actual quotient map consumes, rather than copies, source membership.
# [impl->req~span-set-valuedness~1]
def forward(-A: Data, -B: Data, -L: Data, -P: L -> Type, +q: Raw.Code<A,B,L>,
            valid: Raw.Valid(A,B,L,q), x: Span.Element<L,P>) -> Span.Element<Pair.LinkPair<A,B>,p => Member(A,B,L,P,q,p)>:
  match q:
    case Raw.Code{Fn.Code{s},Fn.Code{t}}:
      match valid:
        case (sv,tv):
          match x:
            case Span.Element{i,member}:
              forward_at(A,B,L,P,q,i,member,sv(i),tv(i))

# The backward action extracts an actual admitted source link from the witness.
# It is well-defined on semantic identities exactly when witnesses agree.
def backward(-A: Data, -B: Data, -L: Data, -P: L -> Type, +q: Raw.Code<A,B,L>,
             y: Span.Element<Pair.LinkPair<A,B>,p => Member(A,B,L,P,q,p)>) -> Span.Element<L,P>:
  match q y:
    case Raw.Code{Fn.Code{s},Fn.Code{t}} Span.Element{Pair.LinkPair{a,b},(x,(member,(hs,ht)))}:
      Span.Element{x,member}

def index(-L: Data, -P: L -> Type, x: Span.Element<L,P>) -> L:
  match x:
    case Span.Element{i,member}:
      i

def witness(-A: Data, -B: Data, -L: Data, -P: L -> Type, +q: Raw.Code<A,B,L>, +p: Pair.LinkPair<A,B>, red: Member(A,B,L,P,q,p)) -> L:
  index(L,P,backward(A,B,L,P,q,Span.Element{p,red}))

# Equality of raw endpoint pairs must imply equality of extracted indices.
def Respects(-A: Data, -B: Data, -L: Data, -P: L -> Type, +q: Raw.Code<A,B,L>) -> Type:
  @+p: Pair.LinkPair<A,B> -> @+p2: Pair.LinkPair<A,B> ->
  @r: Member(A,B,L,P,q,p) -> @r2: Member(A,B,L,P,q,p2) ->
  {p == p2 : Pair.LinkPair<A,B>} ->
  {witness(A,B,L,P,q,p,r) == witness(A,B,L,P,q,p2,r2) : L}

# [proof->req~span-set-valuedness~1]
def injective_respects(-A: Data, -B: Data, -L: Data, -P: L -> Type, +q: Raw.Code<A,B,L>,
                       inj: Relation.Injective(A,B,L,P,q), +p: Pair.LinkPair<A,B>, +p2: Pair.LinkPair<A,B>,
                       red: Member(A,B,L,P,q,p), red2: Member(A,B,L,P,q,p2), eq: {p == p2 : Pair.LinkPair<A,B>}) ->
    {witness(A,B,L,P,q,p,red) == witness(A,B,L,P,q,p2,red2) : L}:
  match q p p2:
    case Raw.Code{Fn.Code{s},Fn.Code{t}} Pair.LinkPair{a,b} Pair.LinkPair{a2,b2}:
      match red:
        case (x,(px,(sx,tx))):
          match red2:
            case (y,(py,(sy,ty))):
              +e: {Pair.LinkPair{a,b} == Pair.LinkPair{a2,b2} : Pair.LinkPair<A,B>} = eq
              inj(x,px,y,py,Span.Ends{
                Equal.trans(A,s(x),a,s(y),sx,Equal.trans(A,a,a2,s(y),Equal.cong(Pair.LinkPair<A,B>,A,Pair.left(A,B),Pair.LinkPair{a,b},Pair.LinkPair{a2,b2},e),Equal.sym(A,s(y),a2,sy))),
                Equal.trans(B,t(x),b,t(y),tx,Equal.trans(B,b,b2,t(y),Equal.cong(Pair.LinkPair<A,B>,B,Pair.right(A,B),Pair.LinkPair{a,b},Pair.LinkPair{a2,b2},e),Equal.sym(B,t(y),b2,ty)))})

def respects_finish(-A: Data, -B: Data, -L: Data, -P: L -> Type, -s: L -> A, -t: L -> B,
                    respects: Respects(A,B,L,P,Raw.Code{Fn.Code{s},Fn.Code{t}}),
                    +x: L, px: P(x), +y: L, py: P(y), es: {s(x) == s(y) : A}, et: {t(x) == t(y) : B},
                    +a: A, +b: B, sa: {a == s(x) : A}, tb: {b == t(x) : B}) -> {x == y : L}:
  +hs: {s(x) == a : A} = Equal.sym(A,a,s(x),sa)
  +ht: {t(x) == b : B} = Equal.sym(B,b,t(x),tb)
  respects(Pair.LinkPair{a,b},Pair.LinkPair{a,b},
    (x,(px,(hs,ht))),
    (y,(py,(Equal.trans(A,s(y),s(x),a,Equal.sym(A,s(x),s(y),es),hs),
            Equal.trans(B,t(y),t(x),b,Equal.sym(B,t(x),t(y),et),ht)))),{==})

def respects_at(-A: Data, -B: Data, -L: Data, -P: L -> Type, +q: Raw.Code<A,B,L>,
                respects: Respects(A,B,L,P,q), +x: L, px: P(x), +y: L, py: P(y),
                ends: Span.Ends<A,B,L,L,q,q,x,y>,
                source: Fn.RealizationAt(L,A,Raw.source(A,B,L,q),x), target: Fn.RealizationAt(L,B,Raw.target(A,B,L,q),x)) -> {x == y : L}:
  match q:
    case Raw.Code{Fn.Code{s},Fn.Code{t}}:
      match ends:
        case Span.Ends{es,et}:
          match source:
            case (a,sa):
              match target:
                case (b,tb):
                  respects_finish(A,B,L,P,s,t,respects,x,px,y,py,es,et,a,b,sa,tb)

# [proof->req~span-set-valuedness~1]
def respects_injective(-A: Data, -B: Data, -L: Data, -P: L -> Type, +q: Raw.Code<A,B,L>,
                       valid: Raw.Valid(A,B,L,q), respects: Respects(A,B,L,P,q)) -> Relation.Injective(A,B,L,P,q):
  match q:
    case Raw.Code{Fn.Code{s},Fn.Code{t}}:
      match valid:
        case (sv,tv):
          x => px => y => py => ends => respects_at(A,B,L,P,q,respects,x,px,y,py,ends,sv(x),tv(x))

# [proof->req~span-set-valuedness~1]
def forward_respects(-A: Data, -B: Data, -L: Data, +q: Raw.Code<A,B,L>, -x: L, -y: L, eq: {x == y : L}) ->
    Span.EqAt(L,L,Pair.LinkPair<A,B>,forward_code(A,B,L,q),forward_code(A,B,L,q),x,y):
  match q:
    case Raw.Code{Fn.Code{s},Fn.Code{t}}:
      Equal.cong(L,Pair.LinkPair<A,B>,z => Pair.LinkPair{s(z),t(z)},x,y,eq)

def inverse_forward_at(-A: Data, -B: Data, -L: Data, -P: L -> Type, +q: Raw.Code<A,B,L>, +x: L, member: P(x),
                       source: Fn.RealizationAt(L,A,Raw.source(A,B,L,q),x), target: Fn.RealizationAt(L,B,Raw.target(A,B,L,q),x)) ->
    {index(L,P,backward(A,B,L,P,q,forward_at(A,B,L,P,q,x,member,source,target))) == x : L}:
  match q:
    case Raw.Code{Fn.Code{s},Fn.Code{t}}:
      match source:
        case (a,hs):
          match target:
            case (b,ht):
              {==}

# [proof->req~span-set-valuedness~1]
def inverse_forward(-A: Data, -B: Data, -L: Data, -P: L -> Type, +q: Raw.Code<A,B,L>,
                    valid: Raw.Valid(A,B,L,q), x: Span.Element<L,P>) ->
    {index(L,P,backward(A,B,L,P,q,forward(A,B,L,P,q,valid,x))) == index(L,P,x) : L}:
  match q:
    case Raw.Code{Fn.Code{s},Fn.Code{t}}:
      match valid:
        case (sv,tv):
          match x:
            case Span.Element{i,member}:
              inverse_forward_at(A,B,L,P,q,i,member,sv(i),tv(i))

def forward_inverse_at(-A: Data, -B: Data, -L: Data, -P: L -> Type, +q: Raw.Code<A,B,L>, +x: L, member: P(x),
                       -a: A, -b: B, ends: Span.EqAt(L,Pair.LinkPair<A,B>,A,Raw.source(A,B,L,q),Raw.source(A,B,Pair.LinkPair<A,B>,Relation.code(A,B)),x,Pair.LinkPair{a,b}) &
                         Span.EqAt(L,Pair.LinkPair<A,B>,B,Raw.target(A,B,L,q),Raw.target(A,B,Pair.LinkPair<A,B>,Relation.code(A,B)),x,Pair.LinkPair{a,b}),
                       source: Fn.RealizationAt(L,A,Raw.source(A,B,L,q),x), target: Fn.RealizationAt(L,B,Raw.target(A,B,L,q),x)) ->
    {index(Pair.LinkPair<A,B>,p => Member(A,B,L,P,q,p),forward_at(A,B,L,P,q,x,member,source,target)) == Pair.LinkPair{a,b} : Pair.LinkPair<A,B>}:
  match q:
    case Raw.Code{Fn.Code{s},Fn.Code{t}}:
      match ends:
        case (es,et):
          match source:
            case (sa,hs):
              match target:
                case (tb,ht):
                  Pair.ext(A,B,sa,a,tb,b,Equal.trans(A,sa,s(x),a,hs,es),Equal.trans(B,tb,t(x),b,ht,et))

def forward_inverse_finish(-A: Data, -B: Data, -L: Data, -P: L -> Type, -s: L -> A, -t: L -> B,
                           +x: L, member: P(x), -a: A, -b: B, hs: {s(x) == a : A}, ht: {t(x) == b : B},
                           sv: Fn.Realizes(L,A,Fn.Code{s}), tv: Fn.Realizes(L,B,Fn.Code{t})) ->
    {index(Pair.LinkPair<A,B>,p => Member(A,B,L,P,Raw.Code{Fn.Code{s},Fn.Code{t}},p),
      forward_at(A,B,L,P,Raw.Code{Fn.Code{s},Fn.Code{t}},x,member,sv(x),tv(x))) == Pair.LinkPair{a,b} : Pair.LinkPair<A,B>}:
  forward_inverse_at(A,B,L,P,Raw.Code{Fn.Code{s},Fn.Code{t}},x,member,a,b,(hs,ht),sv(x),tv(x))

# Both roundtrips compare raw identities, not proof-bearing records.
# [proof->req~span-set-valuedness~1]
def forward_inverse(-A: Data, -B: Data, -L: Data, -P: L -> Type, +q: Raw.Code<A,B,L>,
                    valid: Raw.Valid(A,B,L,q), y: Span.Element<Pair.LinkPair<A,B>,p => Member(A,B,L,P,q,p)>) ->
    {index(Pair.LinkPair<A,B>,p => Member(A,B,L,P,q,p),forward(A,B,L,P,q,valid,backward(A,B,L,P,q,y))) ==
      index(Pair.LinkPair<A,B>,p => Member(A,B,L,P,q,p),y) : Pair.LinkPair<A,B>}:
  match q:
    case Raw.Code{Fn.Code{s},Fn.Code{t}}:
      match valid:
        case (sv,tv):
          match y:
            case Span.Element{Pair.LinkPair{a,b},(x,(member,(hs,ht)))}:
              forward_inverse_finish(A,B,L,P,s,t,x,member,a,b,hs,ht,sv,tv)

# The maps are fixed above. Totality and their raw-index roundtrips are generic;
# the extra obligation is precisely that extraction respects reduced identities.
# [impl->req~span-set-valuedness~1]
type CanonicalIso<-A: Data, -B: Data, -L: Data, -P: L -> Type, -q: Raw.Code<A,B,L>> is Type:
  CanonicalIso{endpoints: Raw.Valid(A,B,L,q), inverse_respects: Respects(A,B,L,P,q)}

# [proof->req~span-set-valuedness~1]
def of_injective(-A: Data, -B: Data, -L: Data, -P: L -> Type, +q: Raw.Code<A,B,L>,
                 valid: Raw.Valid(A,B,L,q), inj: Relation.Injective(A,B,L,P,q)) -> CanonicalIso<A,B,L,P,q>:
  CanonicalIso{valid,p => p2 => red => red2 => eq => injective_respects(A,B,L,P,q,inj,p,p2,red,red2,eq)}

# [proof->req~span-set-valuedness~1]
def to_injective(-A: Data, -B: Data, -L: Data, -P: L -> Type, +q: Raw.Code<A,B,L>, e: CanonicalIso<A,B,L,P,q>) -> Relation.Injective(A,B,L,P,q):
  match e:
    case CanonicalIso{valid,respects}:
      respects_injective(A,B,L,P,q,valid,respects)

def forward_value_at(-A: Data, -B: Data, -L: Data, -P: L -> Type, +q: Raw.Code<A,B,L>, +x: L, -member: P(x),
                     source: Fn.RealizationAt(L,A,Raw.source(A,B,L,q),x), target: Fn.RealizationAt(L,B,Raw.target(A,B,L,q),x)) ->
    Fn.At(L,Pair.LinkPair<A,B>,forward_code(A,B,L,q),x,
      index(Pair.LinkPair<A,B>,p => Member(A,B,L,P,q,p),forward_at(A,B,L,P,q,x,member,source,target))):
  match q:
    case Raw.Code{Fn.Code{s},Fn.Code{t}}:
      match source:
        case (a,hs):
          match target:
            case (b,ht):
              Pair.ext(A,B,a,s(x),b,t(x),hs,ht)

# [proof->req~span-set-valuedness~1]
def forward_value(-A: Data, -B: Data, -L: Data, -P: L -> Type, +q: Raw.Code<A,B,L>,
                  valid: Raw.Valid(A,B,L,q), x: Span.Element<L,P>) ->
    Fn.At(L,Pair.LinkPair<A,B>,forward_code(A,B,L,q),index(L,P,x),
      index(Pair.LinkPair<A,B>,p => Member(A,B,L,P,q,p),forward(A,B,L,P,q,valid,x))):
  match q:
    case Raw.Code{Fn.Code{s},Fn.Code{t}}:
      match valid:
        case (sv,tv):
          match x:
            case Span.Element{i,member}:
              forward_value_at(A,B,L,P,q,i,member,sv(i),tv(i))

# Every reduced link returns a live admitted preimage and the exact endpoint pair.
# Combined with forward_value, this is surjectivity of the actual quotient map.
# [proof->req~span-set-valuedness~1]
def preimage(-A: Data, -B: Data, -L: Data, -P: L -> Type, +q: Raw.Code<A,B,L>,
             y: Span.Element<Pair.LinkPair<A,B>,p => Member(A,B,L,P,q,p)>) ->
    &x: Span.Element<L,P> -> Fn.At(L,Pair.LinkPair<A,B>,forward_code(A,B,L,q),index(L,P,x),
      index(Pair.LinkPair<A,B>,p => Member(A,B,L,P,q,p),y)):
  match q y:
    case Raw.Code{Fn.Code{s},Fn.Code{t}} Span.Element{Pair.LinkPair{a,b},(x,(member,(hs,ht)))}:
      (Span.Element{x,member},Pair.ext(A,B,a,s(x),b,t(x),Equal.sym(A,s(x),a,hs),Equal.sym(B,t(x),b,ht)))

def pair_eq_ends(-A: Data, -B: Data, -L: Data, +q: Raw.Code<A,B,L>, -x: L, -p: Pair.LinkPair<A,B>,
                 eq: Fn.At(L,Pair.LinkPair<A,B>,forward_code(A,B,L,q),x,p)) ->
    Span.Ends<A,B,L,Pair.LinkPair<A,B>,q,Relation.code(A,B),x,p>:
  match q:
    case Raw.Code{Fn.Code{s},Fn.Code{t}}:
      +e: {p == Pair.LinkPair{s(x),t(x)} : Pair.LinkPair<A,B>} = eq
      Span.Ends{
        Equal.sym(A,Pair.left(A,B,p),s(x),Equal.cong(Pair.LinkPair<A,B>,A,Pair.left(A,B),p,Pair.LinkPair{s(x),t(x)},e)),
        Equal.sym(B,Pair.right(A,B,p),t(x),Equal.cong(Pair.LinkPair<A,B>,B,Pair.right(A,B),p,Pair.LinkPair{s(x),t(x)},e))}

# [proof->req~span-set-valuedness~1]
def forward_endpoints(-A: Data, -B: Data, -L: Data, -P: L -> Type, +q: Raw.Code<A,B,L>,
                      valid: Raw.Valid(A,B,L,q), x: Span.Element<L,P>) ->
    Span.Ends<A,B,L,Pair.LinkPair<A,B>,q,Relation.code(A,B),index(L,P,x),
      index(Pair.LinkPair<A,B>,p => Member(A,B,L,P,q,p),forward(A,B,L,P,q,valid,x))>:
  pair_eq_ends(A,B,L,q,index(L,P,x),index(Pair.LinkPair<A,B>,p => Member(A,B,L,P,q,p),forward(A,B,L,P,q,valid,x)),forward_value(A,B,L,P,q,valid,x))

# [proof->req~span-set-valuedness~1]
def backward_endpoints(-A: Data, -B: Data, -L: Data, -P: L -> Type, +q: Raw.Code<A,B,L>,
                       y: Span.Element<Pair.LinkPair<A,B>,p => Member(A,B,L,P,q,p)>) ->
    Span.Ends<A,B,L,Pair.LinkPair<A,B>,q,Relation.code(A,B),index(L,P,backward(A,B,L,P,q,y)),
      index(Pair.LinkPair<A,B>,p => Member(A,B,L,P,q,p),y)>:
  match q y:
    case Raw.Code{Fn.Code{s},Fn.Code{t}} Span.Element{Pair.LinkPair{a,b},(x,(member,(hs,ht)))}:
      Span.Ends{hs,ht}
