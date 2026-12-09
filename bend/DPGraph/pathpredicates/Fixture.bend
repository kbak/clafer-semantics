import Base
import ../semantic/Function.bend as Fn
import ../semantic/Fixture.bend as Logic
import ../span/Span.bend as Raw
import ../admitted/Span.bend as Ends
import ../admitted/Pair.bend as Pair
import ../admitted/Composition.bend as Comp
import ../support/Core.bend as Key
import ../support/Fixture.bend as Support
import ../isomorphism/Iso.bend as Iso
import ../isomorphism/Fixture.bend as Rename
import ./Composition.bend as Composition
import ./Meaning.bend as Meaning

# SoSyM Table 3 equality and B.2.1: retain each composable pair of links.
def parallel(-H: Data) -> Raw.Code<Unit,Unit,H>:
  Rename.parallel(H)

def Path(-H: Data) -> Data:
  Key.Pullback<Unit,Unit,Unit,H,Unit,parallel(H),parallel(Unit)>

def path(-H: Data, +h: H) -> Path(H):
  Key.Pullback{h,Unit{},{==}}

def head(-H: Data, p: Path(H)) -> H:
  Key.first(Unit,Unit,Unit,H,Unit,parallel(H),parallel(Unit),p)

def composite(-H: Data) -> Raw.Code<Unit,Unit,Path(H)>:
  Key.composition(Unit,Unit,Unit,H,Unit,parallel(H),parallel(Unit))

def path_key(-H: Data) -> Fn.Code<Path(H),Pair.LinkPair<H,Unit>>:
  Key.pullback_key(Unit,Unit,Unit,H,Unit,H,Unit,parallel(H),parallel(Unit),Fn.identity(H),Fn.identity(Unit))

def keys(-H: Data, p: Path(H)) -> Pair.LinkPair<H,Unit>:
  Key.key_map(Unit,Unit,Unit,H,Unit,H,Unit,parallel(H),parallel(Unit),x => x,x => x,p)

def unit_code(-H: Data) -> Iso.Code<Path(H),H>:
  Iso.Code{p => h => {keys(H,p) == Pair.LinkPair{h,Unit{}} : Pair.LinkPair<H,Unit>}}

def unit_rel(-H: Data, +p: Path(H)) -> Iso.Rel<Unit,Unit,Path(H),H,composite(H),parallel(H),unit_code(H),p,head(H,p)>:
  match p:
    case Key.Pullback{h,k,m}:
      Iso.Rel{Iso.Witness{Pair.ext(H,Unit,h,h,k,Unit{},{==},Support.unit_equal(k,Unit{}))},Ends.Ends{{==},{==}}}

def unit_out(-H: Data, +p: Path(H), +p2: Path(H), +h: H, +h2: H,
             same: Key.Same(Path(H),Pair.LinkPair<H,Unit>,path_key(H),p,p2),
             first: Iso.Rel<Unit,Unit,Path(H),H,composite(H),parallel(H),unit_code(H),p,h>,
             second: Iso.Rel<Unit,Unit,Path(H),H,composite(H),parallel(H),unit_code(H),p2,h2>) -> {h == h2 : H}:
  match first second:
    case Iso.Rel{Iso.Witness{ph},ends} Iso.Rel{Iso.Witness{p2h2},ends2}:
      Equal.cong(Pair.LinkPair<H,Unit>,H,Pair.left(H,Unit),Pair.LinkPair{h,Unit{}},Pair.LinkPair{h2,Unit{}},
        Equal.trans(Pair.LinkPair<H,Unit>,Pair.LinkPair{h,Unit{}},keys(H,p),Pair.LinkPair{h2,Unit{}},
          Equal.sym(Pair.LinkPair<H,Unit>,keys(H,p),Pair.LinkPair{h,Unit{}},ph),
          Equal.trans(Pair.LinkPair<H,Unit>,keys(H,p),keys(H,p2),Pair.LinkPair{h2,Unit{}},same,p2h2)))

def unit_in(-H: Data, +p: Path(H), +p2: Path(H), +h: H, +h2: H, same: {h == h2 : H},
            first: Iso.Rel<Unit,Unit,Path(H),H,composite(H),parallel(H),unit_code(H),p,h>,
            second: Iso.Rel<Unit,Unit,Path(H),H,composite(H),parallel(H),unit_code(H),p2,h2>) ->
    Key.Same(Path(H),Pair.LinkPair<H,Unit>,path_key(H),p,p2):
  match first second:
    case Iso.Rel{Iso.Witness{ph},ends} Iso.Rel{Iso.Witness{p2h2},ends2}:
      Equal.trans(Pair.LinkPair<H,Unit>,keys(H,p),Pair.LinkPair{h,Unit{}},keys(H,p2),ph,
        Equal.trans(Pair.LinkPair<H,Unit>,Pair.LinkPair{h,Unit{}},Pair.LinkPair{h2,Unit{}},keys(H,p2),
          Pair.ext(H,Unit,h,h2,Unit{},Unit{},same,{==}),
          Equal.sym(Pair.LinkPair<H,Unit>,keys(H,p2),Pair.LinkPair{h2,Unit{}},p2h2)))

# This works for arbitrary H, not merely the finite comparison witnesses.
# [proof->req~predicate-commutation~1]
def triangle(-H: Data) -> Meaning.Commutation(Unit,Unit,Unit,H,Unit,H,H,Unit,H,parallel(H),parallel(Unit),parallel(H),Fn.identity(H),Fn.identity(Unit),Fn.identity(H)):
  Iso.Iso{unit_code(H),
    p => p2 => (head(H,p),(head(H,p2),(unit_rel(H,p),unit_rel(H,p2)))),
    h => h2 => (path(H,h),(path(H,h2),(unit_rel(H,path(H,h)),unit_rel(H,path(H,h2))))),
    p => p2 => h => h2 => same => first => second => unit_out(H,p,p2,h,h2,same,first,second),
    p => p2 => h => h2 => same => first => second => unit_in(H,p,p2,h,h2,same,first,second)}

def empty_triangle() -> Meaning.Commutation(Unit,Unit,Unit,Empty,Unit,Empty,Empty,Unit,Empty,parallel(Empty),parallel(Unit),parallel(Empty),Fn.identity(Empty),Fn.identity(Unit),Fn.identity(Empty)):
  triangle(Empty)

def infinite_triangle() -> Meaning.Commutation(Unit,Unit,Unit,Nat,Unit,Nat,Nat,Unit,Nat,parallel(Nat),parallel(Unit),parallel(Nat),Fn.identity(Nat),Fn.identity(Unit),Fn.identity(Nat)):
  triangle(Nat)

# [proof->req~predicate-examples~1]
def relabeled() -> Meaning.Commutation(Unit,Unit,Unit,Bool,Unit,Bool,Bool,Unit,Bool,parallel(Bool),parallel(Unit),parallel(Bool),Fn.identity(Bool),Fn.identity(Unit),Fn.identity(Bool)):
  Iso.trans(Unit,Unit,Path(Bool),Bool,Bool,Pair.LinkPair<Bool,Unit>,Bool,Bool,
    composite(Bool),parallel(Bool),parallel(Bool),path_key(Bool),Fn.identity(Bool),Fn.identity(Bool),triangle(Bool),Rename.swap())

def no_one_pair(+code: Iso.Code<Path(Bool),Unit>,
                into: Iso.Into(Unit,Unit,Path(Bool),Unit,Pair.LinkPair<Bool,Unit>,Unit,composite(Bool),parallel(Unit),path_key(Bool),Fn.identity(Unit),code),
                +y: Unit, +y2: Unit,
                first: Iso.Rel<Unit,Unit,Path(Bool),Unit,composite(Bool),parallel(Unit),code,path(Bool,False{}),y>,
                second: Iso.Rel<Unit,Unit,Path(Bool),Unit,composite(Bool),parallel(Unit),code,path(Bool,True{}),y2>) -> Empty:
  Logic.false_true(Equal.cong(Pair.LinkPair<Bool,Unit>,Bool,Pair.left(Bool,Unit),Pair.LinkPair{False{},Unit{}},Pair.LinkPair{True{},Unit{}},
    into(path(Bool,False{}),path(Bool,True{}),y,y2,Support.unit_equal(y,y2),first,second)))

def no_one_result(+code: Iso.Code<Path(Bool),Unit>,
                  into: Iso.Into(Unit,Unit,Path(Bool),Unit,Pair.LinkPair<Bool,Unit>,Unit,composite(Bool),parallel(Unit),path_key(Bool),Fn.identity(Unit),code),
                  result: Iso.PairAt(Unit,Unit,Path(Bool),Unit,composite(Bool),parallel(Unit),code,path(Bool,False{}),path(Bool,True{}))) -> Empty:
  match result:
    case (y,(y2,(first,second))):
      no_one_pair(code,into,y,y2,first,second)

# [proof->req~predicate-examples~1]
def one_direct_rejected(e: Iso.Iso<Unit,Unit,Path(Bool),Unit,Pair.LinkPair<Bool,Unit>,Unit,composite(Bool),parallel(Unit),path_key(Bool),Fn.identity(Unit)>) -> Empty:
  match e:
    case Iso.Iso{code,forth,back,out,into}:
      no_one_result(code,into,forth(path(Bool,False{}),path(Bool,True{})))

# The two relations have the same endpoint pair despite unequal link bags.
def composite_red() -> Raw.Red(Unit,Unit,Path(Bool),composite(Bool),Unit{},Unit{}):
  (path(Bool,False{}),({==},{==}))

def direct_red() -> Raw.Red(Unit,Unit,Unit,parallel(Unit),Unit{},Unit{}):
  (Unit{},({==},{==}))

def reductions_forward(+a: Unit, +b: Unit, red: Raw.Red(Unit,Unit,Path(Bool),composite(Bool),a,b)) -> Raw.Red(Unit,Unit,Unit,parallel(Unit),a,b):
  match a b:
    case Unit{} Unit{}:
      direct_red()

def reductions_backward(+a: Unit, +b: Unit, red: Raw.Red(Unit,Unit,Unit,parallel(Unit),a,b)) -> Raw.Red(Unit,Unit,Path(Bool),composite(Bool),a,b):
  match a b:
    case Unit{} Unit{}:
      composite_red()

def outgoing() -> Raw.Code<Bool,Unit,Bool>:
  Raw.Code{Fn.identity(Bool),Fn.Code{x => Unit{}}}

# [proof->req~predicate-inverse~1]
def inverse_witness() -> Meaning.Inverse(Bool,Unit,Bool,Bool,Bool,Bool,outgoing(),Raw.inverse(Bool,Unit,Bool,outgoing()),Fn.identity(Bool),Fn.identity(Bool)):
  Iso.refl(Unit,Bool,Bool,Bool,Raw.inverse(Bool,Unit,Bool,outgoing()),Fn.identity(Bool))

def BackPath() -> Data:
  Key.Pullback<Bool,Unit,Bool,Bool,Bool,outgoing(),Raw.inverse(Bool,Unit,Bool,outgoing())>

def back_composite() -> Raw.Code<Bool,Bool,BackPath()>:
  Key.composition(Bool,Unit,Bool,Bool,Bool,outgoing(),Raw.inverse(Bool,Unit,Bool,outgoing()))

def back_key() -> Fn.Code<BackPath(),Pair.LinkPair<Bool,Bool>>:
  Key.pullback_key(Bool,Unit,Bool,Bool,Bool,Bool,Bool,outgoing(),Raw.inverse(Bool,Unit,Bool,outgoing()),Fn.identity(Bool),Fn.identity(Bool))

def cross_path() -> BackPath():
  Key.Pullback{False{},True{},{==}}

def no_cross_eq(+y: Bool, source: {y == False{} : Bool}, target: {y == True{} : Bool}) -> Empty:
  Logic.false_true(Equal.trans(Bool,False{},y,True{},Equal.sym(Bool,y,False{},source),target))

def no_cross(red: Raw.Red(Bool,Bool,Bool,Comp.identity(Bool),False{},True{})) -> Empty:
  match red:
    case (y,(source,target)):
      no_cross_eq(y,source,target)

# Swapping the legs supplies an inverse predicate, but the returning composite
# also has a path from False to True, so it cannot be the identity span.
# [proof->req~predicate-examples~1]
def inverse_not_categorical(e: Iso.Iso<Bool,Bool,BackPath(),Bool,Pair.LinkPair<Bool,Bool>,Bool,back_composite(),Comp.identity(Bool),back_key(),Fn.identity(Bool)>) -> Empty:
  no_cross(Iso.red_forward(Bool,Bool,BackPath(),Bool,Pair.LinkPair<Bool,Bool>,Bool,back_composite(),Comp.identity(Bool),back_key(),Fn.identity(Bool),e,
    False{},True{},(cross_path(),({==},{==}))))

def read_forward(-H: Data, -K: Data, -q: Raw.Code<Unit,Unit,H>, -r: Raw.Code<Unit,Unit,K>, -code: Iso.Code<H,K>, -x: H,
                 result: Iso.ForwardAt(Unit,Unit,H,K,q,r,code,x)) -> K:
  match result:
    case (y,rel):
      y

def triangle_image(-H: Data, +h: H) -> H:
  read_forward(Path(H),H,composite(H),parallel(H),unit_code(H),path(H,h),
    Iso.forward(Unit,Unit,Path(H),H,Pair.LinkPair<H,Unit>,H,composite(H),parallel(H),path_key(H),Fn.identity(H),triangle(H),path(H,h)))

def relabeled_image(+h: Bool) -> Bool:
  read_forward(Path(Bool),Bool,composite(Bool),parallel(Bool),
    Iso.code(Unit,Unit,Path(Bool),Bool,Pair.LinkPair<Bool,Unit>,Bool,composite(Bool),parallel(Bool),path_key(Bool),Fn.identity(Bool),relabeled()),path(Bool,h),
    Iso.forward(Unit,Unit,Path(Bool),Bool,Pair.LinkPair<Bool,Unit>,Bool,composite(Bool),parallel(Bool),path_key(Bool),Fn.identity(Bool),relabeled(),path(Bool,h)))

def read_backward(-code: Iso.Code<Path(Bool),Bool>, -h: Bool,
                  result: Iso.BackwardAt(Unit,Unit,Path(Bool),Bool,composite(Bool),parallel(Bool),code,h)) -> Path(Bool):
  match result:
    case (p,rel):
      p

def relabeled_preimage(+h: Bool) -> Path(Bool):
  read_backward(Iso.code(Unit,Unit,Path(Bool),Bool,Pair.LinkPair<Bool,Unit>,Bool,composite(Bool),parallel(Bool),path_key(Bool),Fn.identity(Bool),relabeled()),h,
    Iso.backward(Unit,Unit,Path(Bool),Bool,Pair.LinkPair<Bool,Unit>,Bool,composite(Bool),parallel(Bool),path_key(Bool),Fn.identity(Bool),relabeled(),h))

def read_inverse(-h: Bool,
                  result: Iso.ForwardAt(Unit,Bool,Bool,Bool,Raw.inverse(Bool,Unit,Bool,outgoing()),Raw.inverse(Bool,Unit,Bool,outgoing()),Iso.identity_code(Bool,Bool,Fn.identity(Bool)),h)) -> Bool:
  match result:
    case (image,rel):
      image

def inverse_image(+h: Bool) -> Bool:
  read_inverse(h,Iso.forward(Unit,Bool,Bool,Bool,Bool,Bool,Raw.inverse(Bool,Unit,Bool,outgoing()),Raw.inverse(Bool,Unit,Bool,outgoing()),Fn.identity(Bool),Fn.identity(Bool),inverse_witness(),h))

def inverse_target(+h: Bool) -> Bool:
  Fn.observe(Bool,Bool,Raw.target(Unit,Bool,Bool,Raw.inverse(Bool,Unit,Bool,outgoing())),inverse_image(h),Fn.realize_identity(Bool))

# The unchecked candidate acts on the first link identity of a real pullback.
def candidate(x: Bool) -> Bool:
  Bool.not(x)

def candidate_path(p: Path(Bool)) -> Path(Bool):
  match p:
    case Key.Pullback{h,k,m}:
      Key.Pullback{candidate(h),k,{==}}

def flip_path(p: Path(Bool)) -> Path(Bool):
  match p:
    case Key.Pullback{h,k,m}:
      Key.Pullback{Bool.not(h),k,{==}}

def flip_path_reflect(+p: Path(Bool), +q: Path(Bool),
                      same: Key.Same(Path(Bool),Pair.LinkPair<Bool,Unit>,path_key(Bool),flip_path(p),flip_path(q))) ->
    Key.Same(Path(Bool),Pair.LinkPair<Bool,Unit>,path_key(Bool),p,q):
  match p q:
    case Key.Pullback{h,k,m} Key.Pullback{h2,k2,m2}:
      Pair.ext(Bool,Unit,h,h2,k,k2,
        Rename.not_reflect(h,h2,Equal.cong(Pair.LinkPair<Bool,Unit>,Bool,Pair.left(Bool,Unit),Pair.LinkPair{Bool.not(h),k},Pair.LinkPair{Bool.not(h2),k2},same)),
        Support.unit_equal(k,k2))

def lifted_swap() -> Iso.Iso<Unit,Unit,Path(Bool),Path(Bool),Pair.LinkPair<Bool,Unit>,Pair.LinkPair<Bool,Unit>,composite(Bool),composite(Bool),path_key(Bool),path_key(Bool)>:
  Composition.lift(Unit,Unit,Unit,Bool,Unit,Bool,Unit,Bool,Unit,Bool,Unit,
    parallel(Bool),parallel(Unit),parallel(Bool),parallel(Unit),Fn.identity(Bool),Fn.identity(Unit),Fn.identity(Bool),Fn.identity(Unit),
    Rename.swap(),Iso.refl(Unit,Unit,Unit,Unit,parallel(Unit),Fn.identity(Unit)))

def lifted_image(+p: Path(Bool)) -> Path(Bool):
  read_forward(Path(Bool),Path(Bool),composite(Bool),composite(Bool),
    Iso.code(Unit,Unit,Path(Bool),Path(Bool),Pair.LinkPair<Bool,Unit>,Pair.LinkPair<Bool,Unit>,composite(Bool),composite(Bool),path_key(Bool),path_key(Bool),lifted_swap()),p,
    Iso.forward(Unit,Unit,Path(Bool),Path(Bool),Pair.LinkPair<Bool,Unit>,Pair.LinkPair<Bool,Unit>,composite(Bool),composite(Bool),path_key(Bool),path_key(Bool),lifted_swap(),p))

# Independent expected action agrees with the actual composite isomorphism lift.
# [proof->req~predicate-commutation~1]
def flip_lift_action(+p: Path(Bool)) -> Key.Same(Path(Bool),Pair.LinkPair<Bool,Unit>,path_key(Bool),flip_path(p),lifted_image(p)):
  match p:
    case Key.Pullback{h,k,m}:
      {==}

def candidate_endpoints(+p: Path(Bool)) -> Ends.Ends<Unit,Unit,Path(Bool),Path(Bool),composite(Bool),composite(Bool),p,candidate_path(p)>:
  Ends.Ends{{==},{==}}

def main() -> List<&2,Nat>:
  [Logic.bool_tag(head(Bool,candidate_path(path(Bool,False{})))),Logic.bool_tag(head(Bool,candidate_path(path(Bool,True{})))),
   Logic.bool_tag(relabeled_image(False{})),Logic.bool_tag(head(Bool,relabeled_preimage(True{}))),
   Logic.bool_tag(inverse_target(True{})),triangle_image(Nat,5n)]
