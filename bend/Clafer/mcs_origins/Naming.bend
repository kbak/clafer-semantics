import Base
import ./Registry.bend as Registry
import ./Annotations.bend as Annotations
import ./Rules.bend as Rules
import ./Clauses.bend as Clauses
import ./Inclusion.bend as Inclusion
import ../mcs_family/Family.bend as Family
import ../mcs_family/Roles.bend as Roles
import ../mcs_family/Occurrence.bend as Occurrence
import ../mcs_family/WellFormed.bend as WF
import ../mcs_labels/Code.bend as Labels
import ../mcs_labels/Naming.bend as MCSNaming
import ../mcs_descent/Naming.bend as Source
import ../../FormalCD/descent/Naming.bend as Generic
import ../../DPGraph/semantic/Function.bend as Fn

# Independent consumers refer to the identical owner/family/label descriptions.
# These are callable observations and copies of original MCS laws, not an
# assumed FormalCD Naming result.
# [impl->req~clafer-gluing-formalcd~1]
type Inputs<-C: Data,-V: Data,-CR: Data,-MR: Data,-family: Family.Code<C>,-roles: Roles.Code<C,V,family>,-labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,-owners: Fn.Code<V,C>> is Type:
  Inputs{
    canonical_owners: @+v: V -> Annotations.At(C,V,Roles.heads(C,V,family,roles),owners,v),
    user_owners: @+v: V -> Annotations.At(C,V,Roles.heads(C,V,family,roles),owners,v),
    first_owners: @+v: V -> Annotations.At(C,V,Roles.heads(C,V,family,roles),owners,v),
    second_owners: @+v: V -> Annotations.At(C,V,Roles.heads(C,V,family,roles),owners,v),
    canonical_rows: Family.Live(C,family),user_rows: Family.Live(C,family),
    first_rows: Family.Live(C,family),second_rows: Family.Live(C,family),inclusion_rows: Family.Live(C,family),
    second_family: WF.WellFormed<C,family>,user_naming: MCSNaming.Naming<C,V,CR,MR,family,roles,labels>}

def assemble(-C: Data,-V: Data,-CR: Data,-MR: Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,+owners: Fn.Code<V,C>,
    names: Rules.Canonical(C,V,CR,MR,family,roles,labels) & Rules.Inclusion(C,V,CR,MR,family,labels),unique: Rules.Unique(C,family),
    canonical_owners: @+v: V -> Annotations.At(C,V,Roles.heads(C,V,family,roles),owners,v),user_owners: @+v: V -> Annotations.At(C,V,Roles.heads(C,V,family,roles),owners,v),
    first_owners: @+v: V -> Annotations.At(C,V,Roles.heads(C,V,family,roles),owners,v),second_owners: @+v: V -> Annotations.At(C,V,Roles.heads(C,V,family,roles),owners,v),
    canonical_rows: Family.Live(C,family),user_rows: Family.Live(C,family),first_rows: Family.Live(C,family),second_rows: Family.Live(C,family),inclusion_rows: Family.Live(C,family),
    user_naming: MCSNaming.Naming<C,V,CR,MR,family,roles,labels>) ->
    Source.Source(C,V,CR,MR,Registry.Id,family,labels,Annotations.code(C,V,family,owners),Registry.registry()):
  match names:
    case (canonical,inclusion):
      Generic.SourceNaming{
        v => i => given => Clauses.predefined(C,V,CR,MR,family,roles,labels,owners,v,i,canonical_owners(v),Annotations.origins_live(C,family,canonical_rows),canonical,given),
        v => given => i => same => Clauses.user(C,V,CR,MR,family,roles,labels,owners,v,i,user_owners(v),Annotations.origins_live(C,family,user_rows),user_naming,given,same),
        v => w => i => a => b => Clauses.unique(C,V,CR,MR,family,roles,labels,owners,v,w,i,first_owners(v),second_owners(w),Annotations.origins_live(C,family,first_rows),Annotations.origins_live(C,family,second_rows),unique,a,b),
        edge => given => Inclusion.named(C,V,CR,MR,family,labels,owners,edge,inclusion,inclusion_rows,given)}

# All four original gluing naming clauses are derived from family validity,
# cojoining owner observations and MCS naming. No desired Naming premise occurs.
# [proof->req~clafer-gluing-formalcd~1]
def derive(-C: Data,-V: Data,-CR: Data,-MR: Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,+owners: Fn.Code<V,C>,
    inputs: Inputs<C,V,CR,MR,family,roles,labels,owners>,valid: WF.WellFormed<C,family>,naming: MCSNaming.Naming<C,V,CR,MR,family,roles,labels>) ->
    Source.Source(C,V,CR,MR,Registry.Id,family,labels,Annotations.code(C,V,family,owners),Registry.registry()):
  match inputs:
    case Inputs{canonical_owners,user_owners,first_owners,second_owners,canonical_rows,user_rows,first_rows,second_rows,inclusion_rows,second_family,user_naming}:
      assemble(C,V,CR,MR,family,roles,labels,owners,Rules.names(C,V,CR,MR,family,roles,labels,naming),Rules.unique(C,family,valid,second_family),
        canonical_owners,user_owners,first_owners,second_owners,canonical_rows,user_rows,first_rows,second_rows,inclusion_rows,user_naming)
