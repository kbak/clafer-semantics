import Base
import ../mcs_family/Family.bend as Family
import ../mcs_family/Occurrence.bend as Occurrence
import ../mcs_family/Reference.bend as Reference
import ../shape/Roles.bend as ShapeRoles
import ../shape/Slots.bend as Slots
import ../shape_diagram/Declarations.bend as ShapeDeclarations
import ../syntax/Data.bend as Syntax
import ../../FormalCD/reification/BooleanPaths.bend as Boolean
import ../../FormalCD/structure/Metadata.bend as Metadata
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/signature/Index.bend as Index

# SoSyM Figure 16/Table 4, §5.5 and §6.2.4; Clafer.Compile.LocalId.
# Discrete Boolean/DeclKind guard equations have constructive certificate
# uniqueness, so guard proofs never create duplicate semantic formula IDs.

def is_ordinary(mode: Metadata.Mode) -> Bool:
  match mode:
    case Metadata.Ordinary{}: True{}
    case Metadata.Bag{}: False{}
    case Metadata.Inclusion{}: False{}

def SetCode(kind: Syntax.DeclKind) -> Data:
  match kind:
    case Syntax.ReferenceSet{}: Unit
    case Syntax.Basic{}: Empty
    case Syntax.ReferenceBag{}: Empty

def encode_set(-k: Syntax.DeclKind, p: {Syntax.ReferenceSet{} == k : Syntax.DeclKind}) -> SetCode(k):
  %p : SetCode(_)
  Unit{}

def decode_set(+k: Syntax.DeclKind, c: SetCode(k)) -> {Syntax.ReferenceSet{} == k : Syntax.DeclKind}:
  match k:
    case Syntax.ReferenceSet{}: {==}
    case Syntax.Basic{}: Index.absurd({Syntax.ReferenceSet{} == Syntax.Basic{} : Syntax.DeclKind},c)
    case Syntax.ReferenceBag{}: Index.absurd({Syntax.ReferenceSet{} == Syntax.ReferenceBag{} : Syntax.DeclKind},c)

def roundtrip_set(+k: Syntax.DeclKind, +p: {Syntax.ReferenceSet{} == k : Syntax.DeclKind}) ->
    {decode_set(k,encode_set(k,p)) == p : {Syntax.ReferenceSet{} == k : Syntax.DeclKind}}:
  %h@p : {decode_set(_,encode_set(_,h)) == h : {Syntax.ReferenceSet{} == _ : Syntax.DeclKind}}
  {==}

def single_set(+c: Unit, +d: Unit) -> {c == d : Unit}:
  match c d:
    case Unit{} Unit{}: {==}

def set_refl_unique(+p: {Syntax.ReferenceSet{} == Syntax.ReferenceSet{} : Syntax.DeclKind},
    +q: {Syntax.ReferenceSet{} == Syntax.ReferenceSet{} : Syntax.DeclKind}) ->
    {p == q : {Syntax.ReferenceSet{} == Syntax.ReferenceSet{} : Syntax.DeclKind}}:
  %roundtrip_set(Syntax.ReferenceSet{},p) : {_ == q : {Syntax.ReferenceSet{} == Syntax.ReferenceSet{} : Syntax.DeclKind}}
  %roundtrip_set(Syntax.ReferenceSet{},q) : {decode_set(Syntax.ReferenceSet{},encode_set(Syntax.ReferenceSet{},p)) == _ : {Syntax.ReferenceSet{} == Syntax.ReferenceSet{} : Syntax.DeclKind}}
  %single_set(encode_set(Syntax.ReferenceSet{},p),encode_set(Syntax.ReferenceSet{},q)) : {decode_set(Syntax.ReferenceSet{},encode_set(Syntax.ReferenceSet{},p)) == decode_set(Syntax.ReferenceSet{},_) : {Syntax.ReferenceSet{} == Syntax.ReferenceSet{} : Syntax.DeclKind}}
  {==}

def set_cases(-k: Syntax.DeclKind, path: {Syntax.ReferenceSet{} == k : Syntax.DeclKind}) ->
    @+p: {k == Syntax.ReferenceSet{} : Syntax.DeclKind} -> @+q: {k == Syntax.ReferenceSet{} : Syntax.DeclKind} ->
      {p == q : {k == Syntax.ReferenceSet{} : Syntax.DeclKind}}:
  %path : @+p: {_ == Syntax.ReferenceSet{} : Syntax.DeclKind} -> @+q: {_ == Syntax.ReferenceSet{} : Syntax.DeclKind} ->
    {p == q : {_ == Syntax.ReferenceSet{} : Syntax.DeclKind}}
  p => q => set_refl_unique(p,q)

def set_unique(-k: Syntax.DeclKind, +p: {k == Syntax.ReferenceSet{} : Syntax.DeclKind},
    +q: {k == Syntax.ReferenceSet{} : Syntax.DeclKind}) -> {p == q : {k == Syntax.ReferenceSet{} : Syntax.DeclKind}}:
  set_cases(k,Equal.sym(Syntax.DeclKind,k,Syntax.ReferenceSet{},p))(p,q)

def OrdinaryAt(-C: Data, family: Family.Code<C>, -c: C, -map: Family.Maps(C,family,c)) -> Data:
  match family:
    case Family.Code{root,Fn.Code{lookup}}:
      {is_ordinary(Occurrence.mode_function(C,root,lookup,Occurrence.Ordinary{c,map})) == True{} : Bool}

def ParentAt(-C: Data, family: Family.Code<C>, -c: C) -> Data:
  match family:
    case Family.Code{root,Fn.Code{lookup}}: {Reference.present(C,Family.parent(C,lookup(c))) == True{} : Bool}

def ReferenceAt(-C: Data, family: Family.Code<C>, -c: C) -> Data:
  match family:
    case Family.Code{root,Fn.Code{lookup}}: {ShapeRoles.reference(Reference.kind(C,Family.reference(C,lookup(c)))) == True{} : Bool}

def SetAt(-C: Data, family: Family.Code<C>, -c: C) -> Data:
  match family:
    case Family.Code{root,Fn.Code{lookup}}: {Reference.kind(C,Family.reference(C,lookup(c))) == Syntax.ReferenceSet{} : Syntax.DeclKind}

def to_enabled(-b: Bool, ok: {b == True{} : Bool}) -> Slots.Enabled(b):
  %Equal.sym(Bool,b,True{},ok) : Slots.Enabled(_)
  Unit{}

def from_enabled(+b: Bool, slot: Slots.Enabled(b)) -> {b == True{} : Bool}:
  match b:
    case False{}: Index.absurd({False{} == True{} : Bool},slot)
    case True{}: {==}

def set_reference(-kind: Syntax.DeclKind, set: {kind == Syntax.ReferenceSet{} : Syntax.DeclKind}) ->
    Slots.Enabled(ShapeRoles.reference(kind)):
  %Equal.sym(Syntax.DeclKind,kind,Syntax.ReferenceSet{},set) : Slots.Enabled(ShapeRoles.reference(_))
  Unit{}

def set_slot(-kind: Syntax.DeclKind, set: {kind == Syntax.ReferenceSet{} : Syntax.DeclKind}) ->
    Slots.Enabled(ShapeDeclarations.is_set(kind)):
  %Equal.sym(Syntax.DeclKind,kind,Syntax.ReferenceSet{},set) : Slots.Enabled(ShapeDeclarations.is_set(_))
  Unit{}

# [impl->req~clafer-compile-formulas~1]
type LocalId<-C: Data, -family: Family.Code<C>> is Data:
  SetValued{+owner: C, +map: Family.Maps(C,family,owner), +ordinary: OrdinaryAt(C,family,owner,map)}
  Multiplicity{+owner: C, +map: Family.Maps(C,family,owner)}
  Inclusion{+owner: C, +slot: Occurrence.At(C,family,owner)}
  Inverse{+owner: C, +parent: ParentAt(C,family,owner)}
  Commutation{+owner: C, +parent: ParentAt(C,family,owner), +reference: ReferenceAt(C,family,owner)}
  LiteralKey{+owner: C, +set: SetAt(C,family,owner), +parent: ParentAt(C,family,owner)}

# [impl->req~clafer-compile-formulas~1]
def owner(-C: Data, -family: Family.Code<C>, id: LocalId<C,family>) -> C:
  match id:
    case SetValued{c,map,ordinary}: c
    case Multiplicity{c,map}: c
    case Inclusion{c,slot}: c
    case Inverse{c,parent}: c
    case Commutation{c,parent,reference}: c
    case LiteralKey{c,set,parent}: c

# [proof->req~clafer-compile-formulas~1]
def same_set_valued(-C: Data, +family: Family.Code<C>, +c: C, +m: Family.Maps(C,family,c),
    +p: OrdinaryAt(C,family,c,m), +q: OrdinaryAt(C,family,c,m)) ->
    {SetValued{c,m,p} == SetValued{c,m,q} : LocalId<C,family>}:
  match family:
    case Family.Code{root,Fn.Code{lookup}}:
      %Boolean.true_unique(is_ordinary(Occurrence.mode_function(C,root,lookup,Occurrence.Ordinary{c,m})),p,q) : {SetValued{c,m,p} == SetValued{c,m,_} : LocalId<C,Family.Code{root,Fn.Code{lookup}}>}
      {==}

# [proof->req~clafer-compile-formulas~1]
def same_inverse(-C: Data, +family: Family.Code<C>, +c: C,
    +p: ParentAt(C,family,c), +q: ParentAt(C,family,c)) ->
    {Inverse{c,p} == Inverse{c,q} : LocalId<C,family>}:
  match family:
    case Family.Code{root,Fn.Code{lookup}}:
      %Boolean.true_unique(Reference.present(C,Family.parent(C,lookup(c))),p,q) : {Inverse{c,p} == Inverse{c,_} : LocalId<C,Family.Code{root,Fn.Code{lookup}}>}
      {==}

# [proof->req~clafer-compile-formulas~1]
def same_commutation(-C: Data, +family: Family.Code<C>, +c: C,
    +p1: ParentAt(C,family,c), +p2: ParentAt(C,family,c),
    +r1: ReferenceAt(C,family,c), +r2: ReferenceAt(C,family,c)) ->
    {Commutation{c,p1,r1} == Commutation{c,p2,r2} : LocalId<C,family>}:
  match family:
    case Family.Code{root,Fn.Code{lookup}}:
      %Boolean.true_unique(Reference.present(C,Family.parent(C,lookup(c))),p1,p2) : {Commutation{c,p1,r1} == Commutation{c,_,r2} : LocalId<C,Family.Code{root,Fn.Code{lookup}}>}
      %Boolean.true_unique(ShapeRoles.reference(Reference.kind(C,Family.reference(C,lookup(c)))),r1,r2) : {Commutation{c,p1,r1} == Commutation{c,p1,_} : LocalId<C,Family.Code{root,Fn.Code{lookup}}>}
      {==}

# [proof->req~clafer-compile-formulas~1]
def same_key(-C: Data, +family: Family.Code<C>, +c: C,
    +s1: SetAt(C,family,c), +s2: SetAt(C,family,c),
    +p1: ParentAt(C,family,c), +p2: ParentAt(C,family,c)) ->
    {LiteralKey{c,s1,p1} == LiteralKey{c,s2,p2} : LocalId<C,family>}:
  match family:
    case Family.Code{root,Fn.Code{lookup}}:
      %set_unique(Reference.kind(C,Family.reference(C,lookup(c))),s1,s2) : {LiteralKey{c,s1,p1} == LiteralKey{c,_,p2} : LocalId<C,Family.Code{root,Fn.Code{lookup}}>}
      %Boolean.true_unique(Reference.present(C,Family.parent(C,lookup(c))),p1,p2) : {LiteralKey{c,s1,p1} == LiteralKey{c,s1,_} : LocalId<C,Family.Code{root,Fn.Code{lookup}}>}
      {==}

def NoLocalGuards(-C: Data, family: Family.Code<C>, -r: C) -> Type:
  match family:
    case Family.Code{root,Fn.Code{lookup}}:
      ({Reference.present(C,Family.parent(C,lookup(r))) == False{} : Bool} &
       ({ShapeRoles.reference(Reference.kind(C,Family.reference(C,lookup(r)))) == False{} : Bool} &
        {Family.super(C,lookup(r)) == None{} : Maybe<&2,C>}))

def disabled_slot(-b: Bool, off: {b == False{} : Bool}, slot: Slots.Enabled(b)) -> Empty:
  %off : Slots.Enabled(_)
  slot

def disabled_super(-C: Data, -lookup: C -> Family.Row<C>, -c: C, -sup: Maybe<&2,C>,
    off: {sup == None{} : Maybe<&2,C>}, slot: Occurrence.Selected(C,lookup,c,sup)) -> Empty:
  %off : Occurrence.Selected(C,lookup,c,_)
  slot

def no_map_at(-C: Data, -lookup: C -> Family.Row<C>, -c: C,
    no_p: {Reference.present(C,Family.parent(C,lookup(c))) == False{} : Bool},
    no_r: {ShapeRoles.reference(Reference.kind(C,Family.reference(C,lookup(c)))) == False{} : Bool},
    +m: Family.MapBox<C,lookup,c>) -> Empty:
  match m:
    case Family.MapBox{Slots.HeadMap{p}}: disabled_slot(Reference.present(C,Family.parent(C,lookup(c))),no_p,p)
    case Family.MapBox{Slots.TargetMap{p,r}}: disabled_slot(Reference.present(C,Family.parent(C,lookup(c))),no_p,p)
    case Family.MapBox{Slots.ParentMap{p}}: disabled_slot(Reference.present(C,Family.parent(C,lookup(c))),no_p,p)
    case Family.MapBox{Slots.DereferenceMap{r}}: disabled_slot(ShapeRoles.reference(Reference.kind(C,Family.reference(C,lookup(c)))),no_r,r)

def no_local_at(-C: Data, -root: C, -lookup: C -> Family.Row<C>, -r: C,
    guards: ({Reference.present(C,Family.parent(C,lookup(r))) == False{} : Bool} &
             ({ShapeRoles.reference(Reference.kind(C,Family.reference(C,lookup(r)))) == False{} : Bool} &
              {Family.super(C,lookup(r)) == None{} : Maybe<&2,C>})),
    +id: LocalId<C,Family.Code{root,Fn.Code{lookup}}>,
    +at_r: {owner(C,Family.Code{root,Fn.Code{lookup}},id) == r : C}) -> Empty:
  match guards:
    case (no_p,(no_r,no_s)):
      match id:
        case SetValued{c,m,o}:
          no_map_at(C,lookup,c,
            Equal.trans(Bool,Reference.present(C,Family.parent(C,lookup(c))),Reference.present(C,Family.parent(C,lookup(r))),False{},
              Equal.cong(C,Bool,x => Reference.present(C,Family.parent(C,lookup(x))),c,r,at_r),no_p),
            Equal.trans(Bool,ShapeRoles.reference(Reference.kind(C,Family.reference(C,lookup(c)))),ShapeRoles.reference(Reference.kind(C,Family.reference(C,lookup(r)))),False{},
              Equal.cong(C,Bool,x => ShapeRoles.reference(Reference.kind(C,Family.reference(C,lookup(x)))),c,r,at_r),no_r),m)
        case Multiplicity{c,m}:
          no_map_at(C,lookup,c,
            Equal.trans(Bool,Reference.present(C,Family.parent(C,lookup(c))),Reference.present(C,Family.parent(C,lookup(r))),False{},
              Equal.cong(C,Bool,x => Reference.present(C,Family.parent(C,lookup(x))),c,r,at_r),no_p),
            Equal.trans(Bool,ShapeRoles.reference(Reference.kind(C,Family.reference(C,lookup(c)))),ShapeRoles.reference(Reference.kind(C,Family.reference(C,lookup(r)))),False{},
              Equal.cong(C,Bool,x => ShapeRoles.reference(Reference.kind(C,Family.reference(C,lookup(x)))),c,r,at_r),no_r),m)
        case Inclusion{c,Occurrence.SelectedBox{slot}}:
          disabled_super(C,lookup,c,Family.super(C,lookup(c)),
            Equal.trans(Maybe<&2,C>,Family.super(C,lookup(c)),Family.super(C,lookup(r)),None{},
              Equal.cong(C,Maybe<&2,C>,x => Family.super(C,lookup(x)),c,r,at_r),no_s),slot)
        case Inverse{c,p}:
          disabled_slot(Reference.present(C,Family.parent(C,lookup(c))),
            Equal.trans(Bool,Reference.present(C,Family.parent(C,lookup(c))),Reference.present(C,Family.parent(C,lookup(r))),False{},
              Equal.cong(C,Bool,x => Reference.present(C,Family.parent(C,lookup(x))),c,r,at_r),no_p),
            to_enabled(Reference.present(C,Family.parent(C,lookup(c))),p))
        case Commutation{c,p,ref}:
          disabled_slot(Reference.present(C,Family.parent(C,lookup(c))),
            Equal.trans(Bool,Reference.present(C,Family.parent(C,lookup(c))),Reference.present(C,Family.parent(C,lookup(r))),False{},
              Equal.cong(C,Bool,x => Reference.present(C,Family.parent(C,lookup(x))),c,r,at_r),no_p),
            to_enabled(Reference.present(C,Family.parent(C,lookup(c))),p))
        case LiteralKey{c,s,p}:
          disabled_slot(Reference.present(C,Family.parent(C,lookup(c))),
            Equal.trans(Bool,Reference.present(C,Family.parent(C,lookup(c))),Reference.present(C,Family.parent(C,lookup(r))),False{},
              Equal.cong(C,Bool,x => Reference.present(C,Family.parent(C,lookup(x))),c,r,at_r),no_p),
            to_enabled(Reference.present(C,Family.parent(C,lookup(c))),p))

# [proof->req~clafer-compile-formulas~1]
def empty_owner_no_local(-C: Data, +family: Family.Code<C>, -r: C,
    guards: NoLocalGuards(C,family,r), +id: LocalId<C,family>,
    +at_r: {owner(C,family,id) == r : C}) -> Empty:
  match family:
    case Family.Code{root,Fn.Code{lookup}}:
      no_local_at(C,root,lookup,r,guards,id,at_r)
