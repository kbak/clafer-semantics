import Base
import ./Code.bend as Code
import ./Translate.bend as Translate
import ../mcs_family/Family.bend as Family
import ../mcs_family/Occurrence.bend as Occurrence
import ../mcs_family/Roles.bend as Roles
import ../mcs_labels/Code.bend as Labels
import ../mcs_formulas/Code.bend as BankCode
import ../mcs_formulas/Bank.bend as Bank
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram

# SoSyM §6.2.5 / B.4 Definitions 8–10. The graph and formula image are fixed
# by the original referents and full bank. No missing default is added.
# [impl->req~clafer-gluing-declarations~1]
def bank(-C: Data,-V: Data,-CR: Data,-MR: Data,-UV: Data,-UE: Data,-F: Data,-S: Data,-A: @p: S -> Data,-R: @p: S -> Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,+code: Code.Code<C,V,CR,MR,UV,UE,family>,+original: BankCode.Code<C,V,Occurrence.MapId<C,family>,F,S,A,R>) -> BankCode.Code<C,UV,UE,F,S,A,R>:
  Translate.code(C,V,Occurrence.MapId<C,family>,F,S,A,R,UV,UE,original,Code.label(C,V,CR,MR,UV,UE,family,code))

# [impl->req~clafer-gluing-declarations~1]
def diagram(-C: Data,-V: Data,-CR: Data,-MR: Data,-UV: Data,-UE: Data,-F: Data,-S: Data,-A: @p: S -> Data,-R: @p: S -> Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,+code: Code.Code<C,V,CR,MR,UV,UE,family>,+original: BankCode.Code<C,V,Occurrence.MapId<C,family>,F,S,A,R>,endpoints: Graph.ShapeValid(UV,UE,Code.graph(C,V,CR,MR,UV,UE,family,roles,code))) -> Diagram.Object<S,A,R,UV,UE>:
  BankCode.diagram(C,UV,UE,F,S,A,R,Code.graph(C,V,CR,MR,UV,UE,family,roles,code),bank(C,V,CR,MR,UV,UE,F,S,A,R,family,roles,labels,code,original),endpoints)

# [proof->req~clafer-gluing-declarations~1]
def admission(-C: Data,-V: Data,-CR: Data,-MR: Data,-UV: Data,-UE: Data,-F: Data,-S: Data,-A: @p: S -> Data,-R: @p: S -> Data,-arity: @p: S -> Graph.Shape<A(p),R(p)>,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,+code: Code.Code<C,V,CR,MR,UV,UE,family>,+original: BankCode.Code<C,V,Occurrence.MapId<C,family>,F,S,A,R>,signature: Diagram.Signature<S,A,R,arity>,inputs: Code.Inputs(C,V,CR,MR,UV,UE,family,roles,labels,code),
    admitted: Bank.Admission(C,V,Occurrence.MapId<C,family>,F,S,A,R,arity,Roles.graph(C,V,family,roles),original)) ->
    Bank.Admission(C,UV,UE,F,S,A,R,arity,Code.graph(C,V,CR,MR,UV,UE,family,roles,code),bank(C,V,CR,MR,UV,UE,F,S,A,R,family,roles,labels,code,original)):
  Translate.admission(C,V,Occurrence.MapId<C,family>,F,S,A,R,arity,UV,UE,original,Roles.graph(C,V,family,roles),Code.graph(C,V,CR,MR,UV,UE,family,roles,code),Code.label(C,V,CR,MR,UV,UE,family,code),signature,Code.label_valid(C,V,CR,MR,UV,UE,family,roles,labels,code,inputs),admitted)

# [proof->req~clafer-gluing-declarations~1]
def label_hom(-C: Data,-V: Data,-CR: Data,-MR: Data,-UV: Data,-UE: Data,-F: Data,-S: Data,-A: @p: S -> Data,-R: @p: S -> Data,-arity: @p: S -> Graph.Shape<A(p),R(p)>,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,+code: Code.Code<C,V,CR,MR,UV,UE,family>,+original: BankCode.Code<C,V,Occurrence.MapId<C,family>,F,S,A,R>,signature: Diagram.Signature<S,A,R,arity>,inputs: Code.Inputs(C,V,CR,MR,UV,UE,family,roles,labels,code),preservation_inputs: Code.Inputs(C,V,CR,MR,UV,UE,family,roles,labels,code)) ->
    Diagram.Hom<S,A,R,arity,V,Occurrence.MapId<C,family>,UV,UE,Roles.graph(C,V,family,roles),Code.graph(C,V,CR,MR,UV,UE,family,roles,code),BankCode.Member(C,V,Occurrence.MapId<C,family>,F,S,A,R,original),BankCode.Member(C,UV,UE,F,S,A,R,bank(C,V,CR,MR,UV,UE,F,S,A,R,family,roles,labels,code,original))>:
  Translate.hom(C,V,Occurrence.MapId<C,family>,F,S,A,R,arity,UV,UE,original,Roles.graph(C,V,family,roles),Code.graph(C,V,CR,MR,UV,UE,family,roles,code),Code.label(C,V,CR,MR,UV,UE,family,code),signature,
    Code.label_valid(C,V,CR,MR,UV,UE,family,roles,labels,code,inputs),Code.label_valid(C,V,CR,MR,UV,UE,family,roles,labels,code,preservation_inputs))

# Exact image characterization in both constructive directions. The backward
# direction consumes only the fixed source formula function's live observation.
# [proof->req~clafer-gluing-declarations~1]
def declared_image(-C: Data,-V: Data,-CR: Data,-MR: Data,-UV: Data,-UE: Data,-F: Data,-S: Data,-A: @p: S -> Data,-R: @p: S -> Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,+code: Code.Code<C,V,CR,MR,UV,UE,family>,+original: BankCode.Code<C,V,Occurrence.MapId<C,family>,F,S,A,R>,+p: S,+binding: Graph.Code<A(p),R(p),UV,UE>,
    values: Fn.Realizes(F,Formula.Code<S,A,R,V,Occurrence.MapId<C,family>>,BankCode.formulas(C,V,Occurrence.MapId<C,family>,F,S,A,R,original)),
    member: BankCode.Member(C,UV,UE,F,S,A,R,bank(C,V,CR,MR,UV,UE,F,S,A,R,family,roles,labels,code,original),p,binding)) ->
    Translate.Preimage<C,V,Occurrence.MapId<C,family>,F,S,A,R,UV,UE,original,Code.label(C,V,CR,MR,UV,UE,family,code),Formula.Formula{p,binding}>:
  Translate.to_preimage(C,V,Occurrence.MapId<C,family>,F,S,A,R,UV,UE,original,Code.label(C,V,CR,MR,UV,UE,family,code),p,binding,values,member)

# [proof->req~clafer-gluing-declarations~1]
def image_declared(-C: Data,-V: Data,-CR: Data,-MR: Data,-UV: Data,-UE: Data,-F: Data,-S: Data,-A: @p: S -> Data,-R: @p: S -> Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,+code: Code.Code<C,V,CR,MR,UV,UE,family>,+original: BankCode.Code<C,V,Occurrence.MapId<C,family>,F,S,A,R>,+p: S,+binding: Graph.Code<A(p),R(p),UV,UE>,
    image: Translate.Preimage<C,V,Occurrence.MapId<C,family>,F,S,A,R,UV,UE,original,Code.label(C,V,CR,MR,UV,UE,family,code),Formula.Formula{p,binding}>) ->
    BankCode.Member(C,UV,UE,F,S,A,R,bank(C,V,CR,MR,UV,UE,F,S,A,R,family,roles,labels,code,original),p,binding):
  Translate.of_preimage(C,V,Occurrence.MapId<C,family>,F,S,A,R,UV,UE,original,Code.label(C,V,CR,MR,UV,UE,family,code),p,binding,image)
