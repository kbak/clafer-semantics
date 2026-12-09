import Base
import ./Slots.bend as Slots
import ../../DPGraph/signature/Index.bend as Index

# Exact enumeration of every present role. Indices preserve each role identity.
# [impl->req~clafer-finite-traversal~1]

def class_at(+parent: Bool,+reference: Bool,i: Index.At(Slots.classes(parent,reference))) -> Slots.Class(parent,reference):
  match parent reference:
    case False{} False{}:
      match i:
        case Index.ZeroIndex{}: Slots.HeadClass{}
        case Index.NextIndex{bad}: Index.absurd(Slots.Class(parent,reference),bad)
    case False{} True{}:
      match i:
        case Index.ZeroIndex{}: Slots.HeadClass{}
        case Index.NextIndex{Index.ZeroIndex{}}: Slots.TargetClass{Unit{}}
        case Index.NextIndex{Index.NextIndex{bad}}: Index.absurd(Slots.Class(parent,reference),bad)
    case True{} False{}:
      match i:
        case Index.ZeroIndex{}: Slots.HeadClass{}
        case Index.NextIndex{Index.ZeroIndex{}}: Slots.SourceClass{Unit{}}
        case Index.NextIndex{Index.NextIndex{bad}}: Index.absurd(Slots.Class(parent,reference),bad)
    case True{} True{}:
      match i:
        case Index.ZeroIndex{}: Slots.HeadClass{}
        case Index.NextIndex{Index.ZeroIndex{}}: Slots.SourceClass{Unit{}}
        case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}: Slots.TargetClass{Unit{}}
        case Index.NextIndex{Index.NextIndex{Index.NextIndex{bad}}}: Index.absurd(Slots.Class(parent,reference),bad)

def class_index(+parent: Bool,+reference: Bool,role: Slots.Class(parent,reference)) -> Index.At(Slots.classes(parent,reference)):
  match parent reference:
    case False{} False{}:
      match role:
        case Slots.HeadClass{}: Index.ZeroIndex{}
        case Slots.SourceClass{present}: Index.absurd(Index.At(Slots.classes(parent,reference)),present)
        case Slots.TargetClass{present}: Index.absurd(Index.At(Slots.classes(parent,reference)),present)
    case False{} True{}:
      match role:
        case Slots.HeadClass{}: Index.ZeroIndex{}
        case Slots.SourceClass{present}: Index.absurd(Index.At(Slots.classes(parent,reference)),present)
        case Slots.TargetClass{present}: Index.NextIndex{Index.ZeroIndex{}}
    case True{} False{}:
      match role:
        case Slots.HeadClass{}: Index.ZeroIndex{}
        case Slots.SourceClass{present}: Index.NextIndex{Index.ZeroIndex{}}
        case Slots.TargetClass{present}: Index.absurd(Index.At(Slots.classes(parent,reference)),present)
    case True{} True{}:
      match role:
        case Slots.HeadClass{}: Index.ZeroIndex{}
        case Slots.SourceClass{present}: Index.NextIndex{Index.ZeroIndex{}}
        case Slots.TargetClass{present}: Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}

# [proof->req~clafer-finite-traversal~1]
def class_roundtrip(+parent: Bool,+reference: Bool,+role: Slots.Class(parent,reference)) ->
    {class_at(parent,reference,class_index(parent,reference,role)) == role : Slots.Class(parent,reference)}:
  match parent reference:
    case False{} False{}:
      match role:
        case Slots.HeadClass{}:
          {==}
        case Slots.SourceClass{present}:
          Index.absurd({class_at(parent,reference,class_index(parent,reference,role)) == role : Slots.Class(parent,reference)},present)
        case Slots.TargetClass{present}:
          Index.absurd({class_at(parent,reference,class_index(parent,reference,role)) == role : Slots.Class(parent,reference)},present)
    case False{} True{}:
      match role:
        case Slots.HeadClass{}:
          {==}
        case Slots.SourceClass{present}:
          Index.absurd({class_at(parent,reference,class_index(parent,reference,role)) == role : Slots.Class(parent,reference)},present)
        case Slots.TargetClass{present}:
          match present:
            case Unit{}: {==}
    case True{} False{}:
      match role:
        case Slots.HeadClass{}:
          {==}
        case Slots.SourceClass{present}:
          match present:
            case Unit{}: {==}
        case Slots.TargetClass{present}:
          Index.absurd({class_at(parent,reference,class_index(parent,reference,role)) == role : Slots.Class(parent,reference)},present)
    case True{} True{}:
      match role:
        case Slots.HeadClass{}:
          {==}
        case Slots.SourceClass{present}:
          match present:
            case Unit{}: {==}
        case Slots.TargetClass{present}:
          match present:
            case Unit{}: {==}

# [proof->req~clafer-finite-traversal~1]
def class_position(+parent: Bool,+reference: Bool,+i: Index.At(Slots.classes(parent,reference))) ->
    {class_index(parent,reference,class_at(parent,reference,i)) == i : Index.At(Slots.classes(parent,reference))}:
  match parent reference:
    case False{} False{}:
      match i:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{bad}: Index.absurd({class_index(parent,reference,class_at(parent,reference,i)) == i : Index.At(Slots.classes(parent,reference))},bad)
    case False{} True{}:
      match i:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{Index.ZeroIndex{}}: {==}
        case Index.NextIndex{Index.NextIndex{bad}}: Index.absurd({class_index(parent,reference,class_at(parent,reference,i)) == i : Index.At(Slots.classes(parent,reference))},bad)
    case True{} False{}:
      match i:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{Index.ZeroIndex{}}: {==}
        case Index.NextIndex{Index.NextIndex{bad}}: Index.absurd({class_index(parent,reference,class_at(parent,reference,i)) == i : Index.At(Slots.classes(parent,reference))},bad)
    case True{} True{}:
      match i:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{Index.ZeroIndex{}}: {==}
        case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}: {==}
        case Index.NextIndex{Index.NextIndex{Index.NextIndex{bad}}}: Index.absurd({class_index(parent,reference,class_at(parent,reference,i)) == i : Index.At(Slots.classes(parent,reference))},bad)

def map_at(+parent: Bool,+reference: Bool,i: Index.At(Slots.maps(parent,reference))) -> Slots.Maps(parent,reference):
  match parent reference:
    case False{} False{}:
      Index.absurd(Slots.Maps(parent,reference),i)
    case False{} True{}:
      match i:
        case Index.ZeroIndex{}: Slots.DereferenceMap{Unit{}}
        case Index.NextIndex{bad}: Index.absurd(Slots.Maps(parent,reference),bad)
    case True{} False{}:
      match i:
        case Index.ZeroIndex{}: Slots.HeadMap{Unit{}}
        case Index.NextIndex{Index.ZeroIndex{}}: Slots.ParentMap{Unit{}}
        case Index.NextIndex{Index.NextIndex{bad}}: Index.absurd(Slots.Maps(parent,reference),bad)
    case True{} True{}:
      match i:
        case Index.ZeroIndex{}: Slots.HeadMap{Unit{}}
        case Index.NextIndex{Index.ZeroIndex{}}: Slots.ParentMap{Unit{}}
        case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}: Slots.DereferenceMap{Unit{}}
        case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}: Slots.TargetMap{Unit{},Unit{}}
        case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{bad}}}}: Index.absurd(Slots.Maps(parent,reference),bad)

def map_index(+parent: Bool,+reference: Bool,role: Slots.Maps(parent,reference)) -> Index.At(Slots.maps(parent,reference)):
  match parent reference:
    case False{} False{}:
      match role:
        case Slots.HeadMap{p_slot}: Index.absurd(Index.At(Slots.maps(parent,reference)),p_slot)
        case Slots.ParentMap{p_slot}: Index.absurd(Index.At(Slots.maps(parent,reference)),p_slot)
        case Slots.DereferenceMap{r_slot}: Index.absurd(Index.At(Slots.maps(parent,reference)),r_slot)
        case Slots.TargetMap{p_slot,r_slot}: Index.absurd(Index.At(Slots.maps(parent,reference)),p_slot)
    case False{} True{}:
      match role:
        case Slots.HeadMap{p_slot}: Index.absurd(Index.At(Slots.maps(parent,reference)),p_slot)
        case Slots.ParentMap{p_slot}: Index.absurd(Index.At(Slots.maps(parent,reference)),p_slot)
        case Slots.DereferenceMap{r_slot}: Index.ZeroIndex{}
        case Slots.TargetMap{p_slot,r_slot}: Index.absurd(Index.At(Slots.maps(parent,reference)),p_slot)
    case True{} False{}:
      match role:
        case Slots.HeadMap{p_slot}: Index.ZeroIndex{}
        case Slots.ParentMap{p_slot}: Index.NextIndex{Index.ZeroIndex{}}
        case Slots.DereferenceMap{r_slot}: Index.absurd(Index.At(Slots.maps(parent,reference)),r_slot)
        case Slots.TargetMap{p_slot,r_slot}: Index.absurd(Index.At(Slots.maps(parent,reference)),r_slot)
    case True{} True{}:
      match role:
        case Slots.HeadMap{p_slot}: Index.ZeroIndex{}
        case Slots.ParentMap{p_slot}: Index.NextIndex{Index.ZeroIndex{}}
        case Slots.DereferenceMap{r_slot}: Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}
        case Slots.TargetMap{p_slot,r_slot}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}

# [proof->req~clafer-finite-traversal~1]
def map_roundtrip(+parent: Bool,+reference: Bool,+role: Slots.Maps(parent,reference)) ->
    {map_at(parent,reference,map_index(parent,reference,role)) == role : Slots.Maps(parent,reference)}:
  match parent reference:
    case False{} False{}:
      match role:
        case Slots.HeadMap{p_slot}:
          Index.absurd({map_at(parent,reference,map_index(parent,reference,role)) == role : Slots.Maps(parent,reference)},p_slot)
        case Slots.ParentMap{p_slot}:
          Index.absurd({map_at(parent,reference,map_index(parent,reference,role)) == role : Slots.Maps(parent,reference)},p_slot)
        case Slots.DereferenceMap{r_slot}:
          Index.absurd({map_at(parent,reference,map_index(parent,reference,role)) == role : Slots.Maps(parent,reference)},r_slot)
        case Slots.TargetMap{p_slot,r_slot}:
          Index.absurd({map_at(parent,reference,map_index(parent,reference,role)) == role : Slots.Maps(parent,reference)},p_slot)
    case False{} True{}:
      match role:
        case Slots.HeadMap{p_slot}:
          Index.absurd({map_at(parent,reference,map_index(parent,reference,role)) == role : Slots.Maps(parent,reference)},p_slot)
        case Slots.ParentMap{p_slot}:
          Index.absurd({map_at(parent,reference,map_index(parent,reference,role)) == role : Slots.Maps(parent,reference)},p_slot)
        case Slots.DereferenceMap{r_slot}:
          match r_slot:
            case Unit{}: {==}
        case Slots.TargetMap{p_slot,r_slot}:
          Index.absurd({map_at(parent,reference,map_index(parent,reference,role)) == role : Slots.Maps(parent,reference)},p_slot)
    case True{} False{}:
      match role:
        case Slots.HeadMap{p_slot}:
          match p_slot:
            case Unit{}: {==}
        case Slots.ParentMap{p_slot}:
          match p_slot:
            case Unit{}: {==}
        case Slots.DereferenceMap{r_slot}:
          Index.absurd({map_at(parent,reference,map_index(parent,reference,role)) == role : Slots.Maps(parent,reference)},r_slot)
        case Slots.TargetMap{p_slot,r_slot}:
          Index.absurd({map_at(parent,reference,map_index(parent,reference,role)) == role : Slots.Maps(parent,reference)},r_slot)
    case True{} True{}:
      match role:
        case Slots.HeadMap{p_slot}:
          match p_slot:
            case Unit{}: {==}
        case Slots.ParentMap{p_slot}:
          match p_slot:
            case Unit{}: {==}
        case Slots.DereferenceMap{r_slot}:
          match r_slot:
            case Unit{}: {==}
        case Slots.TargetMap{p_slot,r_slot}:
          match p_slot r_slot:
            case Unit{} Unit{}: {==}

# [proof->req~clafer-finite-traversal~1]
def map_position(+parent: Bool,+reference: Bool,+i: Index.At(Slots.maps(parent,reference))) ->
    {map_index(parent,reference,map_at(parent,reference,i)) == i : Index.At(Slots.maps(parent,reference))}:
  match parent reference:
    case False{} False{}:
      Index.absurd({map_index(parent,reference,map_at(parent,reference,i)) == i : Index.At(Slots.maps(parent,reference))},i)
    case False{} True{}:
      match i:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{bad}: Index.absurd({map_index(parent,reference,map_at(parent,reference,i)) == i : Index.At(Slots.maps(parent,reference))},bad)
    case True{} False{}:
      match i:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{Index.ZeroIndex{}}: {==}
        case Index.NextIndex{Index.NextIndex{bad}}: Index.absurd({map_index(parent,reference,map_at(parent,reference,i)) == i : Index.At(Slots.maps(parent,reference))},bad)
    case True{} True{}:
      match i:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{Index.ZeroIndex{}}: {==}
        case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}: {==}
        case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}: {==}
        case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{bad}}}}: Index.absurd({map_index(parent,reference,map_at(parent,reference,i)) == i : Index.At(Slots.maps(parent,reference))},bad)
