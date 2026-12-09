import Base
import ../../DPGraph/signature/Index.bend as Index

# A present slot has exactly Unit data; an absent slot has no constructor.
# No proof field or equality certificate participates in role identity.
def Enabled(flag: Bool) -> Data:
  match flag:
    case False{}: Empty
    case True{}: Unit

type ClassSlots<-P: Data,-R: Data> is Data:
  HeadClass{}
  SourceClass{+present: P}
  TargetClass{+present: R}

type MapSlots<-P: Data,-R: Data> is Data:
  HeadMap{+parent: P}
  ParentMap{+parent: P}
  DereferenceMap{+reference: R}
  TargetMap{+parent: P,+reference: R}

# [impl->req~clafer-individual-shapes~1]
def Class(parent: Bool,reference: Bool) -> Data:
  ClassSlots<Enabled(parent),Enabled(reference)>

def Maps(parent: Bool,reference: Bool) -> Data:
  MapSlots<Enabled(parent),Enabled(reference)>

def source(-P: Data,-R: Data,map: MapSlots<P,R>) -> ClassSlots<P,R>:
  match map:
    case HeadMap{parent}: SourceClass{parent}
    case ParentMap{parent}: HeadClass{}
    case DereferenceMap{reference}: HeadClass{}
    case TargetMap{parent,reference}: SourceClass{parent}

def target(-P: Data,-R: Data,map: MapSlots<P,R>) -> ClassSlots<P,R>:
  match map:
    case HeadMap{parent}: HeadClass{}
    case ParentMap{parent}: SourceClass{parent}
    case DereferenceMap{reference}: TargetClass{reference}
    case TargetMap{parent,reference}: TargetClass{reference}

def classes(parent: Bool,reference: Bool) -> Nat:
  match parent reference:
    case False{} False{}: 1n
    case False{} True{}: 2n
    case True{} False{}: 2n
    case True{} True{}: 3n

def maps(parent: Bool,reference: Bool) -> Nat:
  match parent reference:
    case False{} False{}: 0n
    case False{} True{}: 1n
    case True{} False{}: 2n
    case True{} True{}: 4n
