import Base

# SoSyM B.1 Definition 2 and Appendix 4: relabel links before reduction.
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw
import ../admitted/Span.bend as Ends
import ../isomorphism/Iso.bend as Iso
import ./Image.bend as Image
import ../inclusion/Ambient.bend as Ambient

# Relabeling original semantic links preserves existential navigation.
def transport(-U: Data, -A: Data, -B: Data, -H: Data, -K: Data,
                +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, -fa: Fn.Code<A,U>, -fb: Fn.Code<B,U>,
                -x: U, -y: U, -h: H, +k: K, +a: A, +b: B,
                source: Ends.EqAt(H,A,A,Raw.source(A,B,H,q),Fn.identity(A),h,a),
                target: Ends.EqAt(H,B,B,Raw.target(A,B,H,q),Fn.identity(B),h,b),
                from: Ambient.Equal(A,U,U,fa,Fn.identity(U),a,x), to: Ambient.Equal(B,U,U,fb,Fn.identity(U),b,y),
                ends: Ends.Ends<A,B,H,K,q,r,h,k>) -> Image.Traversal<U,A,B,K,r,fa,fb,x,y>:
  match q r:
    case Raw.Code{Fn.Code{qs},Fn.Code{qt}} Raw.Code{Fn.Code{rs},Fn.Code{rt}}:
      match ends:
        case Ends.Ends{es,et}:
          Image.Traversal{k,a,b,Equal.trans(A,rs(k),qs(h),a,Equal.sym(A,qs(h),rs(k),es),source),
            Equal.trans(B,rt(k),qt(h),b,Equal.sym(B,qt(h),rt(k),et),target),from,to}

def result(-U: Data, -A: Data, -B: Data, -H: Data, -K: Data,
             +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, -fa: Fn.Code<A,U>, -fb: Fn.Code<B,U>, -relation: Iso.Code<H,K>,
             -x: U, -y: U, -h: H, +a: A, +b: B,
             source: Ends.EqAt(H,A,A,Raw.source(A,B,H,q),Fn.identity(A),h,a),
             target: Ends.EqAt(H,B,B,Raw.target(A,B,H,q),Fn.identity(B),h,b),
             from: Ambient.Equal(A,U,U,fa,Fn.identity(U),a,x), to: Ambient.Equal(B,U,U,fb,Fn.identity(U),b,y),
             lifted: Iso.ForwardAt(A,B,H,K,q,r,relation,h)) -> Image.Traversal<U,A,B,K,r,fa,fb,x,y>:
  match lifted:
    case (k,rel):
      transport(U,A,B,H,K,q,r,fa,fb,x,y,h,k,a,b,source,target,from,to,Iso.endpoints(A,B,H,K,q,r,relation,h,k,rel))

# [proof->req~reusable-span-laws~1]
def relation_forward(-U: Data, -A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
                         +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>,
                         -fa: Fn.Code<A,U>, -fb: Fn.Code<B,U>, e: Iso.Iso<A,B,H,K,I,J,q,r,fi,gi>, -x: U, -y: U,
                         path: Image.Traversal<U,A,B,H,q,fa,fb,x,y>) -> Image.Traversal<U,A,B,K,r,fa,fb,x,y>:
  match path:
    case Image.Traversal{+h,a,b,source,target,from,to}:
      result(U,A,B,H,K,q,r,fa,fb,Iso.code(A,B,H,K,I,J,q,r,fi,gi,e),x,y,h,a,b,source,target,from,to,Iso.forward(A,B,H,K,I,J,q,r,fi,gi,e,h))

# [proof->req~reusable-span-laws~1]
def relation_backward(-U: Data, -A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
                          +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>,
                          -fa: Fn.Code<A,U>, -fb: Fn.Code<B,U>, e: Iso.Iso<A,B,H,K,I,J,q,r,fi,gi>, -x: U, -y: U,
                          path: Image.Traversal<U,A,B,K,r,fa,fb,x,y>) -> Image.Traversal<U,A,B,H,q,fa,fb,x,y>:
  relation_forward(U,A,B,K,H,J,I,r,q,gi,fi,fa,fb,Iso.symm(A,B,H,K,I,J,q,r,fi,gi,e),x,y,path)

# [proof->req~reusable-span-laws~1]
def image_forward(-U: Data, -A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
                      +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>,
                      -fa: Fn.Code<A,U>, -fb: Fn.Code<B,U>, e: Iso.Iso<A,B,H,K,I,J,q,r,fi,gi>, -P: U -> Type, -y: U,
                      image: Image.NavigationImage<U,A,B,H,q,fa,fb,P,y>) -> Image.NavigationImage<U,A,B,K,r,fa,fb,P,y>:
  match image:
    case Image.NavigationImage{x,path,member}:
      Image.NavigationImage{x,relation_forward(U,A,B,H,K,I,J,q,r,fi,gi,fa,fb,e,x,y,path),member}

# [proof->req~reusable-span-laws~1]
def image_backward(-U: Data, -A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
                       +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>,
                       -fa: Fn.Code<A,U>, -fb: Fn.Code<B,U>, e: Iso.Iso<A,B,H,K,I,J,q,r,fi,gi>, -P: U -> Type, -y: U,
                       image: Image.NavigationImage<U,A,B,K,r,fa,fb,P,y>) -> Image.NavigationImage<U,A,B,H,q,fa,fb,P,y>:
  image_forward(U,A,B,K,H,J,I,r,q,gi,fi,fa,fb,Iso.symm(A,B,H,K,I,J,q,r,fi,gi,e),P,y,image)
