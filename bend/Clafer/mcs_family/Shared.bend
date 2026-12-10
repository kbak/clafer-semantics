import Base
import ../shape/Slots.bend as Slots
import ../shape/Roles.bend as Roles

# Exact shared class roles with separate existing presence slots. No equality
# certificate or selected-super witness becomes another class/arrow identity.
type Class<-P: Data,-Q: Data,-R: Data,-S: Data> is Data:
  Head{}
  Source{+left: P,+right: Q}
  Target{+left: R,+right: S}

def sub(-P: Data,-Q: Data,-R: Data,-S: Data,role: Class<P,Q,R,S>) -> Slots.ClassSlots<P,R>:
  match role:
    case Head{}: Slots.HeadClass{}
    case Source{p,q}: Slots.SourceClass{p}
    case Target{r,s}: Slots.TargetClass{r}

def sup(-P: Data,-Q: Data,-R: Data,-S: Data,role: Class<P,Q,R,S>) -> Slots.ClassSlots<Q,S>:
  match role:
    case Head{}: Slots.HeadClass{}
    case Source{p,q}: Slots.SourceClass{q}
    case Target{r,s}: Slots.TargetClass{s}

def role(-P: Data,-Q: Data,-R: Data,-S: Data,slot: Class<P,Q,R,S>) -> Roles.ClassRole:
  match slot:
    case Head{}: Roles.HeadRole{}
    case Source{p,q}: Roles.SourceRole{}
    case Target{r,s}: Roles.TargetRole{}

# [proof->req~clafer-mcs-disciplines~1]
def sub_role(-P: Data,-Q: Data,-R: Data,-S: Data,+slot: Class<P,Q,R,S>) ->
    {Roles.class_role(P,R,sub(P,Q,R,S,slot)) == role(P,Q,R,S,slot) : Roles.ClassRole}:
  match slot:
    case Head{}: {==}
    case Source{p,q}: {==}
    case Target{r,s}: {==}

# [proof->req~clafer-mcs-disciplines~1]
def super_role(-P: Data,-Q: Data,-R: Data,-S: Data,+slot: Class<P,Q,R,S>) ->
    {Roles.class_role(Q,S,sup(P,Q,R,S,slot)) == role(P,Q,R,S,slot) : Roles.ClassRole}:
  match slot:
    case Head{}: {==}
    case Source{p,q}: {==}
    case Target{r,s}: {==}
