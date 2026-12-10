import Base
import ./Family.bend as Family
import ./Reference.bend as Reference
import ./Roles.bend as Roles
import ./Cojoining.bend as Cojoining
import ./Live.bend as Live
import ../shape/Slots.bend as Slots
import ../shape/Roles.bend as Local
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Fixture.bend as Logic

# Resolve each local role to its already resolved owner; no name comparison,
# quotient, well-formedness or finite owner inventory is involved.
def vertex(-C: Data,-root: C,lookup: C -> Family.Row<C>,+c: C,slot: Family.Classes(C,Family.Code{root,Fn.Code{lookup}},c)) -> C:
  match slot:
    case Family.ClassBox{Slots.HeadClass{}}: c
    case Family.ClassBox{Slots.SourceClass{parent}}: Reference.get(C,Family.parent(C,lookup(c)),c)
    case Family.ClassBox{Slots.TargetClass{reference}}: Reference.get(C,Reference.target(C,Family.reference(C,lookup(c))),c)

# [impl->req~clafer-mcs-disciplines~1]
def code(-C: Data,+family: Family.Code<C>) -> Roles.Code<C,C,family>:
  match family:
    case Family.Code{root,Fn.Code{lookup}}: Roles.Code{c => slot => vertex(C,root,lookup,c,slot)}

def is_source(role: Local.ClassRole) -> Bool:
  match role:
    case Local.HeadRole{}: False{}
    case Local.SourceRole{}: True{}
    case Local.TargetRole{}: False{}

def is_target(role: Local.ClassRole) -> Bool:
  match role:
    case Local.HeadRole{}: False{}
    case Local.SourceRole{}: False{}
    case Local.TargetRole{}: True{}

# [proof->req~clafer-mcs-disciplines~1]
def parent(-C: Data,+family: Family.Code<C>,+c: C,+p: C,parent: Family.ParentAt(C,family,c,Some{p}),+slot: Family.Classes(C,family,c),
    source: Cojoining.RoleAt(C,family,c,slot,Local.SourceRole{})) -> Cojoining.SameVertices(C,C,family,code(C,family),c,slot,p,Roles.head(C,family,p)):
  match family:
    case Family.Code{root,Fn.Code{lookup}}:
      match slot:
        case Family.ClassBox{Slots.HeadClass{}}: Logic.absurd({c == p : C},Logic.false_true(Equal.cong(Local.ClassRole,Bool,is_source,Local.HeadRole{},Local.SourceRole{},source)))
        case Family.ClassBox{Slots.SourceClass{enabled}}: Equal.cong(Maybe<&2,C>,C,value => Reference.get(C,value,c),Family.parent(C,lookup(c)),Some{p},parent)
        case Family.ClassBox{Slots.TargetClass{enabled}}: Logic.absurd({Reference.get(C,Reference.target(C,Family.reference(C,lookup(c))),c) == p : C},Logic.false_true(Equal.cong(Local.ClassRole,Bool,is_source,Local.TargetRole{},Local.SourceRole{},source)))

# [proof->req~clafer-mcs-disciplines~1]
def target(-C: Data,+family: Family.Code<C>,+c: C,+t: C,target: Family.TargetAt(C,family,c,Some{t}),+slot: Family.Classes(C,family,c),
    selected: Cojoining.RoleAt(C,family,c,slot,Local.TargetRole{})) -> Cojoining.SameVertices(C,C,family,code(C,family),c,slot,t,Roles.head(C,family,t)):
  match family:
    case Family.Code{root,Fn.Code{lookup}}:
      match slot:
        case Family.ClassBox{Slots.HeadClass{}}: Logic.absurd({c == t : C},Logic.false_true(Equal.cong(Local.ClassRole,Bool,is_target,Local.HeadRole{},Local.TargetRole{},selected)))
        case Family.ClassBox{Slots.SourceClass{enabled}}: Logic.absurd({Reference.get(C,Family.parent(C,lookup(c)),c) == t : C},Logic.false_true(Equal.cong(Local.ClassRole,Bool,is_target,Local.SourceRole{},Local.TargetRole{},selected)))
        case Family.ClassBox{Slots.TargetClass{enabled}}: Equal.cong(Maybe<&2,C>,C,value => Reference.get(C,value,c),Reference.target(C,Family.reference(C,lookup(c))),Some{t},target)

# [proof->req~clafer-mcs-disciplines~1]
def cojoining(-C: Data,+family: Family.Code<C>) -> Cojoining.Cojoining<C,C,family,code(C,family)>:
  match family:
    case Family.Code{root,Fn.Code{lookup}}:
      Cojoining.Cojoining{c => d => same => same,v => (v,{==}),
        c => p => equal => slot => source => parent(C,Family.Code{root,Fn.Code{lookup}},c,p,equal,slot,source),
        c => t => equal => slot => selected => target(C,Family.Code{root,Fn.Code{lookup}},c,t,equal,slot,selected)}

def observed_parent(-C: Data,-lookup: C -> Family.Row<C>,+c: C,row: Fn.RealizationAt(C,Family.Row<C>,Fn.Code{lookup},c)) ->
    &v: C -> {v == Reference.get(C,Family.parent(C,lookup(c)),c) : C}:
  match row:
    case (actual,equal):
      (Reference.get(C,Family.parent(C,actual),c),Equal.cong(Family.Row<C>,C,r => Reference.get(C,Family.parent(C,r),c),actual,lookup(c),equal))

def observed_target(-C: Data,-lookup: C -> Family.Row<C>,+c: C,row: Fn.RealizationAt(C,Family.Row<C>,Fn.Code{lookup},c)) ->
    &v: C -> {v == Reference.get(C,Reference.target(C,Family.reference(C,lookup(c))),c) : C}:
  match row:
    case (actual,equal):
      (Reference.get(C,Reference.target(C,Family.reference(C,actual)),c),Equal.cong(Family.Row<C>,C,r => Reference.get(C,Reference.target(C,Family.reference(C,r)),c),actual,lookup(c),equal))

def live_at(-C: Data,-root: C,-lookup: C -> Family.Row<C>,+c: C,+slot: Family.Classes(C,Family.Code{root,Fn.Code{lookup}},c),
    rows: Fn.Realizes(C,Family.Row<C>,Fn.Code{lookup})) -> &v: C -> {v == vertex(C,root,lookup,c,slot) : C}:
  match slot:
    case Family.ClassBox{Slots.HeadClass{}}: (c,{==})
    case Family.ClassBox{Slots.SourceClass{parent}}: observed_parent(C,lookup,c,rows(c))
    case Family.ClassBox{Slots.TargetClass{reference}}: observed_target(C,lookup,c,rows(c))

# [proof->req~clafer-mcs-disciplines~1]
def live(-C: Data,+family: Family.Code<C>,rows: Family.Live(C,family)) -> Roles.Live(C,C,family,code(C,family)):
  match family:
    case Family.Code{root,Fn.Code{lookup}}:
      c => slot => live_at(C,root,lookup,c,slot,rows)

# [proof->req~clafer-mcs-disciplines~1]
def endpoints(-C: Data,+family: Family.Code<C>,source_rows: Family.Live(C,family),source_slots: Family.Live(C,family),
    target_rows: Family.Live(C,family),target_slots: Family.Live(C,family)) -> Roles.Endpoints(C,C,family,code(C,family)):
  Live.endpoints(C,C,family,code(C,family),source_rows,live(C,family,source_slots),target_rows,live(C,family,target_slots))
