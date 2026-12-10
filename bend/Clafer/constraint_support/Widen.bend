import Base
import ./Support.bend as Support
import ./Resolution.bend as Resolution
import ../syntax/Context.bend as Context
import ../syntax/Data.bend as Syntax
import ../syntax/Natural.bend as Natural
import ../syntax/Traversal.bend as Traversal
import ../validity/Occurrence.bend as Occurrence
import ../../DPGraph/navigation/FiniteOrder.bend as Order
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/signature/Index.bend as Index

# Direct super edges, reflexive/transitive inheritance closure, and explicit
# widening paths (SoSyM D.3.1–D.3.2).
type DirectSuper<+ast: Traversal.AST, -sub: Context.DeclId, -sup: Context.DeclId> is Data:
  DirectSuper{
    +at: Occurrence.At(ast),
    +sub_eq: {Occurrence.id(ast,at) == sub : Context.DeclId},
    +sup_eq: {Syntax.super(Occurrence.declaration(ast,at)) == Some{sup} : Maybe<&2,Context.DeclId>}
  }

type Extends<+ast: Traversal.AST, -sub: Context.DeclId, -sup: Context.DeclId> is Data:
  ReflExtends{+same: {sub == sup : Context.DeclId}}
  DirectExtends{+step: DirectSuper<ast,sub,sup>}
  TransExtends{+mid: Context.DeclId, +left: Extends<ast,sub,mid>, +right: Extends<ast,mid,sup>}

def extends_depth(+ast: Traversal.AST, -sub: Context.DeclId, -sup: Context.DeclId, ext: Extends<ast,sub,sup>) -> Nat:
  match ext:
    case ReflExtends{same}: 0n
    case DirectExtends{step}: 0n
    case TransExtends{mid,left,right}:
      1n+Nat.add(extends_depth(ast,sub,mid,left),extends_depth(ast,mid,sup,right))

def le_add_left(+a: Nat, +b: Nat) -> Order.LE(a,Nat.add(a,b)):
  match a:
    case 0n: Unit{}
    case 1n+p: le_add_left(p,b)

def le_step(+a: Nat, +b: Nat, +h: Order.LE(a,b)) -> Order.LE(a,1n+b):
  match a:
    case 0n: Unit{}
    case 1n+p:
      match b:
        case 0n: Index.absurd(Order.LE(p,0n),h)
        case 1n+q: le_step(p,q,h)

def le_add_right(+a: Nat, +b: Nat) -> Order.LE(b,Nat.add(a,b)):
  match a:
    case 0n: Order.refl(b)
    case 1n+p: le_step(b,Nat.add(p,b),le_add_right(p,b))

def extends_steps(+ast: Traversal.AST, -sub: Context.DeclId, -sup: Context.DeclId, ext: Extends<ast,sub,sup>) -> Nat:
  match ext:
    case ReflExtends{same}: 0n
    case DirectExtends{step}: 1n
    case TransExtends{mid,left,right}:
      Nat.add(extends_steps(ast,sub,mid,left),extends_steps(ast,mid,sup,right))

def StepFn(+ast: Traversal.AST, -P: Context.DeclId -> Type) -> Type:
  @+x: Context.DeclId -> @+y: Context.DeclId -> DirectSuper<ast,x,y> -> P(x) -> P(y)

def StepSupply(+ast: Traversal.AST, -P: Context.DeclId -> Type, n: Nat) -> Type:
  match n:
    case 0n: Unit
    case 1n+p: StepFn(ast,P) & StepSupply(ast,P,p)

def prepend_split(+ast: Traversal.AST, -P: Context.DeclId -> Type, -p: Nat, -b: Nat,
    head: StepFn(ast,P),
    pair: (StepSupply(ast,P,p) & StepSupply(ast,P,b))) ->
    (StepSupply(ast,P,1n+p) & StepSupply(ast,P,b)):
  match pair:
    case (left,right): ((head,left),right)

def split_supply(+ast: Traversal.AST, -P: Context.DeclId -> Type, +a: Nat, +b: Nat,
    supply: StepSupply(ast,P,Nat.add(a,b))) ->
    (StepSupply(ast,P,a) & StepSupply(ast,P,b)):
  match a:
    case 0n: (Unit{},supply)
    case 1n+p:
      match supply:
        case (head,rest):
          prepend_split(ast,P,p,b,head,split_supply(ast,P,p,b,rest))

def transport_p(-P: Context.DeclId -> Type, -x: Context.DeclId, -y: Context.DeclId,
    +same: {x == y : Context.DeclId}) -> (P(x) -> P(y)):
  %same : (P(x) -> P(_))
  px => px

def compose_with_split(+ast: Traversal.AST, -P: Context.DeclId -> Type,
    -sub: Context.DeclId, -mid: Context.DeclId, -sup: Context.DeclId,
    -nl: Nat, -nr: Nat,
    run_left: StepSupply(ast,P,nl) -> P(sub) -> P(mid),
    run_right: StepSupply(ast,P,nr) -> P(mid) -> P(sup),
    split: (StepSupply(ast,P,nl) & StepSupply(ast,P,nr)),
    initial: P(sub)) -> P(sup):
  match split:
    case (lsup,rsup): run_right(rsup,run_left(lsup,initial))

def extends_refl(+ast: Traversal.AST, -x: Context.DeclId) -> Extends<ast,x,x>:
  ReflExtends{{==}}

def preserves_bounded(+ast: Traversal.AST, -P: Context.DeclId -> Type, +bound: Nat,
    +sub: Context.DeclId, +sup: Context.DeclId, +ext: Extends<ast,sub,sup>,
    +fits: Order.LE(extends_depth(ast,sub,sup,ext),bound),
    supply: StepSupply(ast,P,extends_steps(ast,sub,sup,ext)),
    initial: P(sub)) -> P(sup):
  match bound:
    case 0n:
      match ext:
        case ReflExtends{same}:
          transport_p(P,sub,sup,same)(initial)
        case DirectExtends{step}:
          match supply:
            case (fn,rest): fn(sub,sup,step,initial)
        case TransExtends{mid,left,right}:
          Index.absurd(P(sup),fits)
    case 1n+n:
      match ext:
        case ReflExtends{same}:
          transport_p(P,sub,sup,same)(initial)
        case DirectExtends{step}:
          match supply:
            case (fn,rest): fn(sub,sup,step,initial)
        case TransExtends{mid,left,right}:
          compose_with_split(ast,P,sub,mid,sup,
            extends_steps(ast,sub,mid,left),extends_steps(ast,mid,sup,right),
            lsup => init => preserves_bounded(ast,P,n,sub,mid,left,
              Natural.trans(extends_depth(ast,sub,mid,left),Nat.add(extends_depth(ast,sub,mid,left),extends_depth(ast,mid,sup,right)),n,
                le_add_left(extends_depth(ast,sub,mid,left),extends_depth(ast,mid,sup,right)),fits),lsup,init),
            rsup => midp => preserves_bounded(ast,P,n,mid,sup,right,
              Natural.trans(extends_depth(ast,mid,sup,right),Nat.add(extends_depth(ast,sub,mid,left),extends_depth(ast,mid,sup,right)),n,
                le_add_right(extends_depth(ast,sub,mid,left),extends_depth(ast,mid,sup,right)),fits),rsup,midp),
            split_supply(ast,P,extends_steps(ast,sub,mid,left),extends_steps(ast,mid,sup,right),supply),initial)

# [proof->req~clafer-core-support~1]
def extends_preserves(+ast: Traversal.AST, -P: Context.DeclId -> Type,
    +sub: Context.DeclId, +sup: Context.DeclId, +ext: Extends<ast,sub,sup>,
    supply: StepSupply(ast,P,extends_steps(ast,sub,sup,ext)),
    initial: P(sub)) -> P(sup):
  +d: Nat = extends_depth(ast,sub,sup,ext)
  preserves_bounded(ast,P,d,sub,sup,ext,Order.refl(d),supply,initial)

# [impl->req~clafer-core-typing~1]
type Widen<+s: Support.Support, -x: Support.Vertex(s), -y: Support.Vertex(s)> is Data:
  SameWiden{+same: {Support.class_id(s,x) == Support.class_id(s,y) : Context.DeclId}}
  InclusionWiden{
    +edge: Support.Edge(s),
    +is_inclusion: {Support.map_kind(s,edge) == Support.InclusionKind{} : Support.MapKind},
    +source_eq: {Support.map_source(s,edge) == x : Support.Vertex(s)},
    +target_eq: {Support.map_target(s,edge) == y : Support.Vertex(s)}
  }
  TransWiden{
    +mid: Support.Vertex(s),
    +left: Widen<s,x,mid>,
    +right: Widen<s,mid,y>
  }

def widen_refl(+s: Support.Support, -x: Support.Vertex(s)) -> Widen<s,x,x>:
  SameWiden{{==}}

def is_incl_kind(k: Support.MapKind) -> Bool:
  match k:
    case Support.InclusionKind{}: True{}
    case _: False{}

def ref_inclusion_super(+ast: Traversal.AST, +s: Support.Support, +i: Occurrence.At(ast),
    +r: Support.MapRef<Support.class_count(s)>,
    +endpoints: Resolution.KindEndpoints(ast,s,i,r),
    +is_incl: {Support.ref_kind(Support.class_count(s),r) == Support.InclusionKind{} : Support.MapKind}) ->
    DirectSuper<ast,Support.class_id(s,Support.ref_source(Support.class_count(s),r)),
      Support.class_id(s,Support.ref_target(Support.class_count(s),r))>:
  match r:
    case Support.MapRef{owner,kind,src,dst,name}:
      match kind:
        case Support.InclusionKind{}:
          match endpoints:
            case Support.PairD{sub_eq,sup_eq}:
              DirectSuper{i,sub_eq,sup_eq}
        case Support.HeadKind{}:
          Index.absurd(DirectSuper<ast,Support.class_id(s,src),Support.class_id(s,dst)>,
            Logic.false_true(Equal.cong(Support.MapKind,Bool,is_incl_kind,Support.HeadKind{},Support.InclusionKind{},is_incl)))
        case Support.ParentKind{}:
          Index.absurd(DirectSuper<ast,Support.class_id(s,src),Support.class_id(s,dst)>,
            Logic.false_true(Equal.cong(Support.MapKind,Bool,is_incl_kind,Support.ParentKind{},Support.InclusionKind{},is_incl)))
        case Support.DereferenceKind{}:
          Index.absurd(DirectSuper<ast,Support.class_id(s,src),Support.class_id(s,dst)>,
            Logic.false_true(Equal.cong(Support.MapKind,Bool,is_incl_kind,Support.DereferenceKind{},Support.InclusionKind{},is_incl)))
        case Support.TargetKind{}:
          Index.absurd(DirectSuper<ast,Support.class_id(s,src),Support.class_id(s,dst)>,
            Logic.false_true(Equal.cong(Support.MapKind,Bool,is_incl_kind,Support.TargetKind{},Support.InclusionKind{},is_incl)))

def inclusion_direct(+ast: Traversal.AST, +s: Support.Support, +e: Support.Edge(s),
    +mr: Resolution.MapResolved(ast,s,e),
    +is_incl: {Support.map_kind(s,e) == Support.InclusionKind{} : Support.MapKind},
    -x: Support.Vertex(s), -y: Support.Vertex(s),
    +src_eq: {Support.map_source(s,e) == x : Support.Vertex(s)},
    +dst_eq: {Support.map_target(s,e) == y : Support.Vertex(s)}) ->
    DirectSuper<ast,Support.class_id(s,x),Support.class_id(s,y)>:
  match mr:
    case Resolution.MapRefResolved{at,owner_eq,endpoints}:
      %Equal.cong(Support.Vertex(s),Context.DeclId,v => Support.class_id(s,v),Support.map_source(s,e),x,src_eq) :
        DirectSuper<ast,_,Support.class_id(s,y)>
      %Equal.cong(Support.Vertex(s),Context.DeclId,v => Support.class_id(s,v),Support.map_target(s,e),y,dst_eq) :
        DirectSuper<ast,Support.class_id(s,Support.map_source(s,e)),_>
      ref_inclusion_super(ast,s,at,Support.map_ref(s,e),endpoints,is_incl)

def widen_depth(+s: Support.Support, -x: Support.Vertex(s), -y: Support.Vertex(s), w: Widen<s,x,y>) -> Nat:
  match w:
    case SameWiden{same}: 0n
    case InclusionWiden{edge,is_incl,src_eq,dst_eq}: 0n
    case TransWiden{mid,left,right}:
      1n+Nat.add(widen_depth(s,x,mid,left),widen_depth(s,mid,y,right))

def widen_resolved_bounded(+ast: Traversal.AST, +s: Support.Support, +res: Resolution.Resolved<ast,s>,
    +bound: Nat, -x: Support.Vertex(s), -y: Support.Vertex(s), +w: Widen<s,x,y>,
    +fits: Order.LE(widen_depth(s,x,y,w),bound)) ->
    Extends<ast,Support.class_id(s,x),Support.class_id(s,y)>:
  match bound:
    case 0n:
      match w:
        case SameWiden{same}:
          ReflExtends{same}
        case InclusionWiden{edge,is_incl,src_eq,dst_eq}:
          DirectExtends{inclusion_direct(ast,s,edge,Resolution.map_resolved(ast,s,edge,res),is_incl,x,y,src_eq,dst_eq)}
        case TransWiden{mid,left,right}:
          Index.absurd(Extends<ast,Support.class_id(s,x),Support.class_id(s,y)>,fits)
    case 1n+n:
      match w:
        case SameWiden{same}:
          ReflExtends{same}
        case InclusionWiden{edge,is_incl,src_eq,dst_eq}:
          DirectExtends{inclusion_direct(ast,s,edge,Resolution.map_resolved(ast,s,edge,res),is_incl,x,y,src_eq,dst_eq)}
        case TransWiden{mid,left,right}:
          TransExtends{Support.class_id(s,mid),
            widen_resolved_bounded(ast,s,res,n,x,mid,left,
              Natural.trans(widen_depth(s,x,mid,left),Nat.add(widen_depth(s,x,mid,left),widen_depth(s,mid,y,right)),n,
                le_add_left(widen_depth(s,x,mid,left),widen_depth(s,mid,y,right)),fits)),
            widen_resolved_bounded(ast,s,res,n,mid,y,right,
              Natural.trans(widen_depth(s,mid,y,right),Nat.add(widen_depth(s,x,mid,left),widen_depth(s,mid,y,right)),n,
                le_add_right(widen_depth(s,x,mid,left),widen_depth(s,mid,y,right)),fits))}

# [proof->req~clafer-core-support~1]
def widen_resolved(+ast: Traversal.AST, +s: Support.Support, +res: Resolution.Resolved<ast,s>,
    -x: Support.Vertex(s), -y: Support.Vertex(s), +w: Widen<s,x,y>) ->
    Extends<ast,Support.class_id(s,x),Support.class_id(s,y)>:
  +d: Nat = widen_depth(s,x,y,w)
  widen_resolved_bounded(ast,s,res,d,x,y,w,Order.refl(d))
