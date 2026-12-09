import Base
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw
import ../admitted/Span.bend as Ends
import ../support/Core.bend as Key

# SoSyM B.1: isomorphism concerns represented links, not their support copies.
# A fixed witnessed relation makes all pairwise lifts globally coherent.
# [impl->req~span-representation~1]
type Code<-H: Data, -K: Data> is Data:
  Code{-rel: H -> K -> Data}

type Witness<-P: Data> is Data:
  Witness{+proof: P}

def Core(-H: Data, -K: Data, code: Code<H,K>, -x: H, -y: K) -> Data:
  match code:
    case Code{rel}:
      Witness<rel(x,y)>

type Rel<-A: Data, -B: Data, -H: Data, -K: Data,
         -q: Raw.Code<A,B,H>, -r: Raw.Code<A,B,K>, -code: Code<H,K>, -x: H, -y: K> is Data:
  Rel{+core: Core(H,K,code,x,y), +ends: Ends.Ends<A,B,H,K,q,r,x,y>}

def PairAt(-A: Data, -B: Data, -H: Data, -K: Data,
           -q: Raw.Code<A,B,H>, -r: Raw.Code<A,B,K>, -code: Code<H,K>, -x: H, -x2: H) -> Type:
  &y: K -> (&y2: K -> (Rel<A,B,H,K,q,r,code,x,y> & Rel<A,B,H,K,q,r,code,x2,y2>))

def BackAt(-A: Data, -B: Data, -H: Data, -K: Data,
           -q: Raw.Code<A,B,H>, -r: Raw.Code<A,B,K>, -code: Code<H,K>, -y: K, -y2: K) -> Type:
  &x: H -> (&x2: H -> (Rel<A,B,H,K,q,r,code,x,y> & Rel<A,B,H,K,q,r,code,x2,y2>))

def Forth(-A: Data, -B: Data, -H: Data, -K: Data,
          -q: Raw.Code<A,B,H>, -r: Raw.Code<A,B,K>, -code: Code<H,K>) -> Type:
  @+x: H -> @+x2: H -> PairAt(A,B,H,K,q,r,code,x,x2)

def Back(-A: Data, -B: Data, -H: Data, -K: Data,
         -q: Raw.Code<A,B,H>, -r: Raw.Code<A,B,K>, -code: Code<H,K>) -> Type:
  @+y: K -> @+y2: K -> BackAt(A,B,H,K,q,r,code,y,y2)

def Out(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
        -q: Raw.Code<A,B,H>, -r: Raw.Code<A,B,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, -code: Code<H,K>) -> Type:
  @+x: H -> @+x2: H -> @+y: K -> @+y2: K -> Key.Same(H,I,fi,x,x2) ->
  Rel<A,B,H,K,q,r,code,x,y> -> Rel<A,B,H,K,q,r,code,x2,y2> -> Key.Same(K,J,gi,y,y2)

def Into(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
         -q: Raw.Code<A,B,H>, -r: Raw.Code<A,B,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, -code: Code<H,K>) -> Type:
  @+x: H -> @+x2: H -> @+y: K -> @+y2: K -> Key.Same(K,J,gi,y,y2) ->
  Rel<A,B,H,K,q,r,code,x,y> -> Rel<A,B,H,K,q,r,code,x2,y2> -> Key.Same(H,I,fi,x,x2)

type Iso<-A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
         -q: Raw.Code<A,B,H>, -r: Raw.Code<A,B,K>, -fi: Fn.Code<H,I>, -gi: Fn.Code<K,J>> is Type:
  Iso{+code: Code<H,K>, forth: Forth(A,B,H,K,q,r,code), back: Back(A,B,H,K,q,r,code),
      out: Out(A,B,H,K,I,J,q,r,fi,gi,code), into: Into(A,B,H,K,I,J,q,r,fi,gi,code)}

def code(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
         -q: Raw.Code<A,B,H>, -r: Raw.Code<A,B,K>, -fi: Fn.Code<H,I>, -gi: Fn.Code<K,J>, e: Iso<A,B,H,K,I,J,q,r,fi,gi>) -> Code<H,K>:
  match e:
    case Iso{relation,forth,back,out,into}:
      relation

def endpoints(-A: Data, -B: Data, -H: Data, -K: Data, -q: Raw.Code<A,B,H>, -r: Raw.Code<A,B,K>,
              -relation: Code<H,K>, -x: H, -y: K, rel: Rel<A,B,H,K,q,r,relation,x,y>) -> Ends.Ends<A,B,H,K,q,r,x,y>:
  match rel:
    case Rel{core,ends}:
      ends

def identity_code(-H: Data, -I: Data, +key: Fn.Code<H,I>) -> Code<H,H>:
  Code{x => y => Key.Same(H,I,key,x,y)}

def identity_out(-A: Data, -B: Data, -H: Data, -I: Data, -q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>,
                  -x: H, -x2: H, -y: H, -y2: H, same: Key.Same(H,I,key,x,x2),
                  first: Rel<A,B,H,H,q,q,identity_code(H,I,key),x,y>, second: Rel<A,B,H,H,q,q,identity_code(H,I,key),x2,y2>) -> Key.Same(H,I,key,y,y2):
  match first second:
    case Rel{Witness{xy},ends} Rel{Witness{x2y2},ends2}:
      Key.same_trans(H,I,key,y,x,y2,Key.same_sym(H,I,key,x,y,xy),Key.same_trans(H,I,key,x,x2,y2,same,x2y2))

def identity_in(-A: Data, -B: Data, -H: Data, -I: Data, -q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>,
                 -x: H, -x2: H, -y: H, -y2: H, same: Key.Same(H,I,key,y,y2),
                 first: Rel<A,B,H,H,q,q,identity_code(H,I,key),x,y>, second: Rel<A,B,H,H,q,q,identity_code(H,I,key),x2,y2>) -> Key.Same(H,I,key,x,x2):
  match first second:
    case Rel{Witness{xy},ends} Rel{Witness{x2y2},ends2}:
      Key.same_trans(H,I,key,x,y,x2,xy,Key.same_trans(H,I,key,y,y2,x2,same,Key.same_sym(H,I,key,x2,y2,x2y2)))

# [proof->req~span-representation~1]
def refl(-A: Data, -B: Data, -H: Data, -I: Data, +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>) -> Iso<A,B,H,H,I,I,q,q,key,key>:
  Iso{identity_code(H,I,key),
    x => x2 => (x,(x2,(Rel{Witness{Key.same_refl(H,I,key,x)},Ends.ends_refl(A,B,H,q,x)},Rel{Witness{Key.same_refl(H,I,key,x2)},Ends.ends_refl(A,B,H,q,x2)}))),
    x => x2 => (x,(x2,(Rel{Witness{Key.same_refl(H,I,key,x)},Ends.ends_refl(A,B,H,q,x)},Rel{Witness{Key.same_refl(H,I,key,x2)},Ends.ends_refl(A,B,H,q,x2)}))),
    x => x2 => y => y2 => same => first => second => identity_out(A,B,H,I,q,key,x,x2,y,y2,same,first,second),
    x => x2 => y => y2 => same => first => second => identity_in(A,B,H,I,q,key,x,x2,y,y2,same,first,second)}

def flip(-A: Data, -B: Data, -H: Data, -K: Data, -q: Raw.Code<A,B,H>, -r: Raw.Code<A,B,K>, -relation: Code<H,K>) -> Code<K,H>:
  Code{y => x => Rel<A,B,H,K,q,r,relation,x,y>}

def flip_rel(-A: Data, -B: Data, -H: Data, -K: Data, +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +relation: Code<H,K>,
              -x: H, -y: K, +rel: Rel<A,B,H,K,q,r,relation,x,y>) -> Rel<A,B,K,H,r,q,flip(A,B,H,K,q,r,relation),y,x>:
  Rel{Witness{rel},Ends.ends_sym(A,B,H,K,q,r,x,y,endpoints(A,B,H,K,q,r,relation,x,y,rel))}

def unflip(-A: Data, -B: Data, -H: Data, -K: Data, -q: Raw.Code<A,B,H>, -r: Raw.Code<A,B,K>, -relation: Code<H,K>,
            -x: H, -y: K, rel: Rel<A,B,K,H,r,q,flip(A,B,H,K,q,r,relation),y,x>) -> Rel<A,B,H,K,q,r,relation,x,y>:
  match rel:
    case Rel{Witness{original},ends}:
      original

def flip_back(-A: Data, -B: Data, -H: Data, -K: Data, +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +relation: Code<H,K>,
               -y: K, -y2: K, result: BackAt(A,B,H,K,q,r,relation,y,y2)) -> PairAt(A,B,K,H,r,q,flip(A,B,H,K,q,r,relation),y,y2):
  match result:
    case (x,(x2,(first,second))):
      (x,(x2,(flip_rel(A,B,H,K,q,r,relation,x,y,first),flip_rel(A,B,H,K,q,r,relation,x2,y2,second))))

def flip_forth(-A: Data, -B: Data, -H: Data, -K: Data, +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +relation: Code<H,K>,
                -x: H, -x2: H, result: PairAt(A,B,H,K,q,r,relation,x,x2)) -> BackAt(A,B,K,H,r,q,flip(A,B,H,K,q,r,relation),x,x2):
  match result:
    case (y,(y2,(first,second))):
      (y,(y2,(flip_rel(A,B,H,K,q,r,relation,x,y,first),flip_rel(A,B,H,K,q,r,relation,x2,y2,second))))

# [proof->req~span-representation~1]
def symm(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
          +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, e: Iso<A,B,H,K,I,J,q,r,fi,gi>) -> Iso<A,B,K,H,J,I,r,q,gi,fi>:
  match e:
    case Iso{relation,forth,back,out,into}:
      Iso{flip(A,B,H,K,q,r,relation),
        y => y2 => flip_back(A,B,H,K,q,r,relation,y,y2,back(y,y2)),
        x => x2 => flip_forth(A,B,H,K,q,r,relation,x,x2,forth(x,x2)),
        y => y2 => x => x2 => same => first => second => into(x,x2,y,y2,same,unflip(A,B,H,K,q,r,relation,x,y,first),unflip(A,B,H,K,q,r,relation,x2,y2,second)),
        y => y2 => x => x2 => same => first => second => out(x,x2,y,y2,same,unflip(A,B,H,K,q,r,relation,x,y,first),unflip(A,B,H,K,q,r,relation,x2,y2,second))}

# Composition witnesses retain the actual intermediate support and both actions.
type Composite<-A: Data, -B: Data, -H: Data, -K: Data, -M: Data,
               -q: Raw.Code<A,B,H>, -r: Raw.Code<A,B,K>, -s: Raw.Code<A,B,M>,
               -f: Code<H,K>, -g: Code<K,M>, -x: H, -z: M> is Data:
  Composite{+middle: K, +first: Rel<A,B,H,K,q,r,f,x,middle>, +second: Rel<A,B,K,M,r,s,g,middle,z>}

def compose_code(-A: Data, -B: Data, -H: Data, -K: Data, -M: Data,
                 -q: Raw.Code<A,B,H>, -r: Raw.Code<A,B,K>, -s: Raw.Code<A,B,M>, -f: Code<H,K>, -g: Code<K,M>) -> Code<H,M>:
  Code{x => z => Composite<A,B,H,K,M,q,r,s,f,g,x,z>}

# [proof->req~span-representation~1]
def joined(-A: Data, -B: Data, -H: Data, -K: Data, -M: Data,
            +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +s: Raw.Code<A,B,M>, +f: Code<H,K>, +g: Code<K,M>,
            -x: H, +y: K, -z: M, +first: Rel<A,B,H,K,q,r,f,x,y>, +second: Rel<A,B,K,M,r,s,g,y,z>) ->
    Rel<A,B,H,M,q,s,compose_code(A,B,H,K,M,q,r,s,f,g),x,z>:
  Rel{Witness{Composite{y,first,second}},Ends.ends_trans(A,B,H,K,M,q,r,s,x,y,z,
    endpoints(A,B,H,K,q,r,f,x,y,first),endpoints(A,B,K,M,r,s,g,y,z,second))}

def forth_finish(-A: Data, -B: Data, -H: Data, -K: Data, -M: Data,
                  +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +s: Raw.Code<A,B,M>, +f: Code<H,K>, +g: Code<K,M>,
                  -x: H, -x2: H, +y: K, +y2: K, first: Rel<A,B,H,K,q,r,f,x,y>, second: Rel<A,B,H,K,q,r,f,x2,y2>,
                  result: PairAt(A,B,K,M,r,s,g,y,y2)) -> PairAt(A,B,H,M,q,s,compose_code(A,B,H,K,M,q,r,s,f,g),x,x2):
  match result:
    case (z,(z2,(next,next2))):
      (z,(z2,(joined(A,B,H,K,M,q,r,s,f,g,x,y,z,first,next),joined(A,B,H,K,M,q,r,s,f,g,x2,y2,z2,second,next2))))

def forth_at(-A: Data, -B: Data, -H: Data, -K: Data, -M: Data,
              +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +s: Raw.Code<A,B,M>, +f: Code<H,K>, +g: Code<K,M>,
              -x: H, -x2: H, +y: K, +y2: K, first: Rel<A,B,H,K,q,r,f,x,y>, second: Rel<A,B,H,K,q,r,f,x2,y2>,
              next: Forth(A,B,K,M,r,s,g)) -> PairAt(A,B,H,M,q,s,compose_code(A,B,H,K,M,q,r,s,f,g),x,x2):
  forth_finish(A,B,H,K,M,q,r,s,f,g,x,x2,y,y2,first,second,next(y,y2))

def forth_step(-A: Data, -B: Data, -H: Data, -K: Data, -M: Data,
                +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +s: Raw.Code<A,B,M>, +f: Code<H,K>, +g: Code<K,M>,
                -x: H, -x2: H, next: Forth(A,B,K,M,r,s,g), result: PairAt(A,B,H,K,q,r,f,x,x2)) ->
    PairAt(A,B,H,M,q,s,compose_code(A,B,H,K,M,q,r,s,f,g),x,x2):
  match result:
    case (y,(y2,(first,second))):
      forth_at(A,B,H,K,M,q,r,s,f,g,x,x2,y,y2,first,second,next)

def back_finish(-A: Data, -B: Data, -H: Data, -K: Data, -M: Data,
                 +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +s: Raw.Code<A,B,M>, +f: Code<H,K>, +g: Code<K,M>,
                 +y: K, +y2: K, -z: M, -z2: M, first: Rel<A,B,K,M,r,s,g,y,z>, second: Rel<A,B,K,M,r,s,g,y2,z2>,
                 result: BackAt(A,B,H,K,q,r,f,y,y2)) -> BackAt(A,B,H,M,q,s,compose_code(A,B,H,K,M,q,r,s,f,g),z,z2):
  match result:
    case (x,(x2,(next,next2))):
      (x,(x2,(joined(A,B,H,K,M,q,r,s,f,g,x,y,z,next,first),joined(A,B,H,K,M,q,r,s,f,g,x2,y2,z2,next2,second))))

def back_at(-A: Data, -B: Data, -H: Data, -K: Data, -M: Data,
             +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +s: Raw.Code<A,B,M>, +f: Code<H,K>, +g: Code<K,M>,
             +y: K, +y2: K, -z: M, -z2: M, first: Rel<A,B,K,M,r,s,g,y,z>, second: Rel<A,B,K,M,r,s,g,y2,z2>,
             next: Back(A,B,H,K,q,r,f)) -> BackAt(A,B,H,M,q,s,compose_code(A,B,H,K,M,q,r,s,f,g),z,z2):
  back_finish(A,B,H,K,M,q,r,s,f,g,y,y2,z,z2,first,second,next(y,y2))

def back_step(-A: Data, -B: Data, -H: Data, -K: Data, -M: Data,
               +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +s: Raw.Code<A,B,M>, +f: Code<H,K>, +g: Code<K,M>,
               -z: M, -z2: M, next: Back(A,B,H,K,q,r,f), result: BackAt(A,B,K,M,r,s,g,z,z2)) ->
    BackAt(A,B,H,M,q,s,compose_code(A,B,H,K,M,q,r,s,f,g),z,z2):
  match result:
    case (y,(y2,(first,second))):
      back_at(A,B,H,K,M,q,r,s,f,g,y,y2,z,z2,first,second,next)

def compose_out(-A: Data, -B: Data, -H: Data, -K: Data, -M: Data, -I: Data, -J: Data, -N: Data,
                 +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +s: Raw.Code<A,B,M>,
                 +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, +hi: Fn.Code<M,N>, +f: Code<H,K>, +g: Code<K,M>,
                 ef: Out(A,B,H,K,I,J,q,r,fi,gi,f), eg: Out(A,B,K,M,J,N,r,s,gi,hi,g),
                 +x: H, +x2: H, +z: M, +z2: M, same: Key.Same(H,I,fi,x,x2),
                 first: Rel<A,B,H,M,q,s,compose_code(A,B,H,K,M,q,r,s,f,g),x,z>,
                 second: Rel<A,B,H,M,q,s,compose_code(A,B,H,K,M,q,r,s,f,g),x2,z2>) -> Key.Same(M,N,hi,z,z2):
  match first second:
    case Rel{Witness{Composite{y,left,right}},ends} Rel{Witness{Composite{y2,left2,right2}},ends2}:
      eg(y,y2,z,z2,ef(x,x2,y,y2,same,left,left2),right,right2)

def compose_in(-A: Data, -B: Data, -H: Data, -K: Data, -M: Data, -I: Data, -J: Data, -N: Data,
                +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +s: Raw.Code<A,B,M>,
                +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, +hi: Fn.Code<M,N>, +f: Code<H,K>, +g: Code<K,M>,
                ef: Into(A,B,H,K,I,J,q,r,fi,gi,f), eg: Into(A,B,K,M,J,N,r,s,gi,hi,g),
                +x: H, +x2: H, +z: M, +z2: M, same: Key.Same(M,N,hi,z,z2),
                first: Rel<A,B,H,M,q,s,compose_code(A,B,H,K,M,q,r,s,f,g),x,z>,
                second: Rel<A,B,H,M,q,s,compose_code(A,B,H,K,M,q,r,s,f,g),x2,z2>) -> Key.Same(H,I,fi,x,x2):
  match first second:
    case Rel{Witness{Composite{y,left,right}},ends} Rel{Witness{Composite{y2,left2,right2}},ends2}:
      ef(x,x2,y,y2,eg(y,y2,z,z2,same,right,right2),left,left2)

# [proof->req~span-representation~1]
def trans(-A: Data, -B: Data, -H: Data, -K: Data, -M: Data, -I: Data, -J: Data, -N: Data,
           +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +s: Raw.Code<A,B,M>,
           +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, +hi: Fn.Code<M,N>,
           e: Iso<A,B,H,K,I,J,q,r,fi,gi>, h: Iso<A,B,K,M,J,N,r,s,gi,hi>) -> Iso<A,B,H,M,I,N,q,s,fi,hi>:
  match e h:
    case Iso{f,ef,eb,eo,ei} Iso{g,hf,hb,ho,hi2}:
      Iso{compose_code(A,B,H,K,M,q,r,s,f,g),
        x => x2 => forth_step(A,B,H,K,M,q,r,s,f,g,x,x2,hf,ef(x,x2)),
        z => z2 => back_step(A,B,H,K,M,q,r,s,f,g,z,z2,eb,hb(z,z2)),
        x => x2 => z => z2 => same => first => second => compose_out(A,B,H,K,M,I,J,N,q,r,s,fi,gi,hi,f,g,eo,ho,x,x2,z,z2,same,first,second),
        x => x2 => z => z2 => same => first => second => compose_in(A,B,H,K,M,I,J,N,q,r,s,fi,gi,hi,f,g,ei,hi2,x,x2,z,z2,same,first,second)}

def ForwardAt(-A: Data, -B: Data, -H: Data, -K: Data, -q: Raw.Code<A,B,H>, -r: Raw.Code<A,B,K>, -relation: Code<H,K>, -x: H) -> Type:
  &y: K -> Rel<A,B,H,K,q,r,relation,x,y>

def BackwardAt(-A: Data, -B: Data, -H: Data, -K: Data, -q: Raw.Code<A,B,H>, -r: Raw.Code<A,B,K>, -relation: Code<H,K>, -y: K) -> Type:
  &x: H -> Rel<A,B,H,K,q,r,relation,x,y>

def forward_result(-A: Data, -B: Data, -H: Data, -K: Data, -q: Raw.Code<A,B,H>, -r: Raw.Code<A,B,K>, -relation: Code<H,K>, -x: H,
                    result: PairAt(A,B,H,K,q,r,relation,x,x)) -> ForwardAt(A,B,H,K,q,r,relation,x):
  match result:
    case (y,(y2,(first,second))):
      (y,first)

def backward_result(-A: Data, -B: Data, -H: Data, -K: Data, -q: Raw.Code<A,B,H>, -r: Raw.Code<A,B,K>, -relation: Code<H,K>, -y: K,
                     result: BackAt(A,B,H,K,q,r,relation,y,y)) -> BackwardAt(A,B,H,K,q,r,relation,y):
  match result:
    case (x,(x2,(first,second))):
      (x,first)

def lift_forward(-A: Data, -B: Data, -H: Data, -K: Data, -q: Raw.Code<A,B,H>, -r: Raw.Code<A,B,K>, -relation: Code<H,K>,
                  forth: Forth(A,B,H,K,q,r,relation), +x: H) -> ForwardAt(A,B,H,K,q,r,relation,x):
  forward_result(A,B,H,K,q,r,relation,x,forth(x,x))

def lift_backward(-A: Data, -B: Data, -H: Data, -K: Data, -q: Raw.Code<A,B,H>, -r: Raw.Code<A,B,K>, -relation: Code<H,K>,
                   back: Back(A,B,H,K,q,r,relation), +y: K) -> BackwardAt(A,B,H,K,q,r,relation,y):
  backward_result(A,B,H,K,q,r,relation,y,back(y,y))

# [proof->req~span-representation~1]
def forward(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
             +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, e: Iso<A,B,H,K,I,J,q,r,fi,gi>, +x: H) ->
    ForwardAt(A,B,H,K,q,r,code(A,B,H,K,I,J,q,r,fi,gi,e),x):
  match e:
    case Iso{relation,forth,back,out,into}:
      lift_forward(A,B,H,K,q,r,relation,forth,x)

# [proof->req~span-representation~1]
def backward(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
              +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, e: Iso<A,B,H,K,I,J,q,r,fi,gi>, +y: K) ->
    BackwardAt(A,B,H,K,q,r,code(A,B,H,K,I,J,q,r,fi,gi,e),y):
  match e:
    case Iso{relation,forth,back,out,into}:
      lift_backward(A,B,H,K,q,r,relation,back,y)

# Global determinacy applies to any live relation witnesses, including pair lifts.
# [proof->req~span-representation~1]
def same_out(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
              +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, e: Iso<A,B,H,K,I,J,q,r,fi,gi>,
              +x: H, +x2: H, +y: K, +y2: K, same: Key.Same(H,I,fi,x,x2),
              first: Rel<A,B,H,K,q,r,code(A,B,H,K,I,J,q,r,fi,gi,e),x,y>,
              second: Rel<A,B,H,K,q,r,code(A,B,H,K,I,J,q,r,fi,gi,e),x2,y2>) -> Key.Same(K,J,gi,y,y2):
  match e:
    case Iso{relation,forth,back,out,into}:
      out(x,x2,y,y2,same,first,second)

# [proof->req~span-representation~1]
def same_in(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
             +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, e: Iso<A,B,H,K,I,J,q,r,fi,gi>,
             +x: H, +x2: H, +y: K, +y2: K, same: Key.Same(K,J,gi,y,y2),
             first: Rel<A,B,H,K,q,r,code(A,B,H,K,I,J,q,r,fi,gi,e),x,y>,
             second: Rel<A,B,H,K,q,r,code(A,B,H,K,I,J,q,r,fi,gi,e),x2,y2>) -> Key.Same(H,I,fi,x,x2):
  match e:
    case Iso{relation,forth,back,out,into}:
      into(x,x2,y,y2,same,first,second)

def RoundtripForth(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data,
                    -q: Raw.Code<A,B,H>, -r: Raw.Code<A,B,K>, +fi: Fn.Code<H,I>, -relation: Code<H,K>, -x: H) -> Type:
  &y: K -> (&x2: H -> (Rel<A,B,H,K,q,r,relation,x,y> & (Rel<A,B,H,K,q,r,relation,x2,y> & Key.Same(H,I,fi,x2,x))))

def RoundtripBack(-A: Data, -B: Data, -H: Data, -K: Data, -J: Data,
                   -q: Raw.Code<A,B,H>, -r: Raw.Code<A,B,K>, +gi: Fn.Code<K,J>, -relation: Code<H,K>, -y: K) -> Type:
  &x: H -> (&y2: K -> (Rel<A,B,H,K,q,r,relation,x,y> & (Rel<A,B,H,K,q,r,relation,x,y2> & Key.Same(K,J,gi,y2,y))))

def roundtrip_forth_package(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
                             +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, +relation: Code<H,K>,
                             into: Into(A,B,H,K,I,J,q,r,fi,gi,relation), +x: H, +y: K, +x2: H,
                             +first: Rel<A,B,H,K,q,r,relation,x,y>, +second: Rel<A,B,H,K,q,r,relation,x2,y>) -> RoundtripForth(A,B,H,K,I,q,r,fi,relation,x):
  (y,(x2,(first,(second,into(x2,x,y,y,Key.same_refl(K,J,gi,y),second,first)))))

def roundtrip_forth_finish(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
                            +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, +relation: Code<H,K>,
                            into: Into(A,B,H,K,I,J,q,r,fi,gi,relation), +x: H, +y: K, first: Rel<A,B,H,K,q,r,relation,x,y>,
                            result: BackwardAt(A,B,H,K,q,r,relation,y)) -> RoundtripForth(A,B,H,K,I,q,r,fi,relation,x):
  match result:
    case (x2,second):
      roundtrip_forth_package(A,B,H,K,I,J,q,r,fi,gi,relation,into,x,y,x2,first,second)

def roundtrip_forth_at(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
                        +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, +relation: Code<H,K>,
                        back: Back(A,B,H,K,q,r,relation), into: Into(A,B,H,K,I,J,q,r,fi,gi,relation), +x: H, +y: K,
                        first: Rel<A,B,H,K,q,r,relation,x,y>) -> RoundtripForth(A,B,H,K,I,q,r,fi,relation,x):
  roundtrip_forth_finish(A,B,H,K,I,J,q,r,fi,gi,relation,into,x,y,first,lift_backward(A,B,H,K,q,r,relation,back,y))

def roundtrip_forth_step(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
                          +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, +relation: Code<H,K>,
                          back: Back(A,B,H,K,q,r,relation), into: Into(A,B,H,K,I,J,q,r,fi,gi,relation), +x: H,
                          result: ForwardAt(A,B,H,K,q,r,relation,x)) -> RoundtripForth(A,B,H,K,I,q,r,fi,relation,x):
  match result:
    case (y,first):
      roundtrip_forth_at(A,B,H,K,I,J,q,r,fi,gi,relation,back,into,x,y,first)

# The returned supports are produced by the actual forward and backward lifts.
# [proof->req~span-representation~1]
def roundtrip_forth(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
                     +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, e: Iso<A,B,H,K,I,J,q,r,fi,gi>, +x: H) ->
    RoundtripForth(A,B,H,K,I,q,r,fi,code(A,B,H,K,I,J,q,r,fi,gi,e),x):
  match e:
    case Iso{relation,forth,back,out,into}:
      roundtrip_forth_step(A,B,H,K,I,J,q,r,fi,gi,relation,back,into,x,lift_forward(A,B,H,K,q,r,relation,forth,x))

def roundtrip_back_package(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
                            +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, +relation: Code<H,K>,
                            out: Out(A,B,H,K,I,J,q,r,fi,gi,relation), +y: K, +x: H, +y2: K,
                            +first: Rel<A,B,H,K,q,r,relation,x,y>, +second: Rel<A,B,H,K,q,r,relation,x,y2>) -> RoundtripBack(A,B,H,K,J,q,r,gi,relation,y):
  (x,(y2,(first,(second,out(x,x,y2,y,Key.same_refl(H,I,fi,x),second,first)))))

def roundtrip_back_finish(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
                           +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, +relation: Code<H,K>,
                           out: Out(A,B,H,K,I,J,q,r,fi,gi,relation), +y: K, +x: H, first: Rel<A,B,H,K,q,r,relation,x,y>,
                           result: ForwardAt(A,B,H,K,q,r,relation,x)) -> RoundtripBack(A,B,H,K,J,q,r,gi,relation,y):
  match result:
    case (y2,second):
      roundtrip_back_package(A,B,H,K,I,J,q,r,fi,gi,relation,out,y,x,y2,first,second)

def roundtrip_back_at(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
                       +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, +relation: Code<H,K>,
                       forth: Forth(A,B,H,K,q,r,relation), out: Out(A,B,H,K,I,J,q,r,fi,gi,relation), +y: K, +x: H,
                       first: Rel<A,B,H,K,q,r,relation,x,y>) -> RoundtripBack(A,B,H,K,J,q,r,gi,relation,y):
  roundtrip_back_finish(A,B,H,K,I,J,q,r,fi,gi,relation,out,y,x,first,lift_forward(A,B,H,K,q,r,relation,forth,x))

def roundtrip_back_step(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
                         +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, +relation: Code<H,K>,
                         forth: Forth(A,B,H,K,q,r,relation), out: Out(A,B,H,K,I,J,q,r,fi,gi,relation), +y: K,
                         result: BackwardAt(A,B,H,K,q,r,relation,y)) -> RoundtripBack(A,B,H,K,J,q,r,gi,relation,y):
  match result:
    case (x,first):
      roundtrip_back_at(A,B,H,K,I,J,q,r,fi,gi,relation,forth,out,y,x,first)

# [proof->req~span-representation~1]
def roundtrip_back(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
                    +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, e: Iso<A,B,H,K,I,J,q,r,fi,gi>, +y: K) ->
    RoundtripBack(A,B,H,K,J,q,r,gi,code(A,B,H,K,I,J,q,r,fi,gi,e),y):
  match e:
    case Iso{relation,forth,back,out,into}:
      roundtrip_back_step(A,B,H,K,I,J,q,r,fi,gi,relation,forth,out,y,lift_backward(A,B,H,K,q,r,relation,back,y))

def red_finish(-A: Data, -B: Data, -H: Data, -K: Data,
                -qs: H -> A, -qt: H -> B, -rs: K -> A, -rt: K -> B, -relation: Code<H,K>, -x: H, -a: A, -b: B,
                hs: {qs(x) == a : A}, ht: {qt(x) == b : B},
                result: ForwardAt(A,B,H,K,Raw.Code{Fn.Code{qs},Fn.Code{qt}},Raw.Code{Fn.Code{rs},Fn.Code{rt}},relation,x)) ->
    Raw.Red(A,B,K,Raw.Code{Fn.Code{rs},Fn.Code{rt}},a,b):
  match result:
    case (y,Rel{core,Ends.Ends{es,et}}):
      (y,(Equal.trans(A,rs(y),qs(x),a,Equal.sym(A,qs(x),rs(y),es),hs),
          Equal.trans(B,rt(y),qt(x),b,Equal.sym(B,qt(x),rt(y),et),ht)))

# [proof->req~span-representation~1]
def red_forward(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
                 +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, e: Iso<A,B,H,K,I,J,q,r,fi,gi>,
                 -a: A, -b: B, red: Raw.Red(A,B,H,q,a,b)) -> Raw.Red(A,B,K,r,a,b):
  match q r:
    case Raw.Code{Fn.Code{qs},Fn.Code{qt}} Raw.Code{Fn.Code{rs},Fn.Code{rt}}:
      match e:
        case Iso{relation,forth,back,out,into}:
          match red:
            case (x,(hs,ht)):
              red_finish(A,B,H,K,qs,qt,rs,rt,relation,x,a,b,hs,ht,lift_forward(A,B,H,K,q,r,relation,forth,x))

# [proof->req~span-representation~1]
def red_backward(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
                  +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, e: Iso<A,B,H,K,I,J,q,r,fi,gi>,
                  -a: A, -b: B, red: Raw.Red(A,B,K,r,a,b)) -> Raw.Red(A,B,H,q,a,b):
  red_forward(A,B,K,H,J,I,r,q,gi,fi,symm(A,B,H,K,I,J,q,r,fi,gi,e),a,b,red)
