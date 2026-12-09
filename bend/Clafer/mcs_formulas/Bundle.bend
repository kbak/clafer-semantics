import Base
import ./Code.bend as BankCode
import ./Bank.bend as Bank
import ./WellFormed.bend as Formulas
import ../mcs_family/Family.bend as Family
import ../mcs_family/WellFormed.bend as FamilyValidity
import ../mcs_family/Occurrence.bend as Occurrence
import ../mcs_family/Roles.bend as Roles
import ../mcs_family/Cojoining.bend as Cojoining
import ../mcs_labels/Code.bend as Labels
import ../mcs_labels/Naming.bend as Naming
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram

# SoSyM Tables 5–8: independent structural disciplines are bundled once.
# No model of the semantic metamodel, compilation or gluing is asserted.
# [impl->req~clafer-mcs-metamodel~1]
type Code<-C: Data,-V: Data,-F: Data,-CR: Data,-MR: Data,-S: Data,-A: @s: S -> Data,-R: @s: S -> Data> is Data:
  Code{+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,
    +labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,
    +formulas: BankCode.Code<C,V,Occurrence.MapId<C,family>,F,S,A,R>}

def Maps(-C: Data,-V: Data,-F: Data,-CR: Data,-MR: Data,-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,code: Code<C,V,F,CR,MR,S,A,R>) -> Data:
  match code:
    case Code{family,roles,labels,formulas}: Occurrence.MapId<C,family>

def shape(-C: Data,-V: Data,-F: Data,-CR: Data,-MR: Data,-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,+code: Code<C,V,F,CR,MR,S,A,R>) -> Graph.Shape<V,Maps(C,V,F,CR,MR,S,A,R,code)>:
  match code:
    case Code{family,roles,labels,formulas}: Roles.graph(C,V,family,roles)

def bank(-C: Data,-V: Data,-F: Data,-CR: Data,-MR: Data,-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,+code: Code<C,V,F,CR,MR,S,A,R>) -> BankCode.Code<C,V,Maps(C,V,F,CR,MR,S,A,R,code),F,S,A,R>:
  match code:
    case Code{family,roles,labels,formulas}: formulas

# [impl->req~clafer-mcs-disciplines~1]
type ValidParts<-C: Data,-V: Data,-F: Data,-CR: Data,-MR: Data,-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,-family: Family.Code<C>,-roles: Roles.Code<C,V,family>,-labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,-formulas: BankCode.Code<C,V,Occurrence.MapId<C,family>,F,S,A,R>> is Type:
  ValidParts{family_validity: FamilyValidity.WellFormed<C,family>,cojoining: Cojoining.Cojoining<C,V,family,roles>,
    naming: Naming.Naming<C,V,CR,MR,family,roles,labels>,formula_validity: Formulas.WellFormed<C,V,Occurrence.MapId<C,family>,F,S,A,R,formulas>}

def Valid(-C: Data,-V: Data,-F: Data,-CR: Data,-MR: Data,-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,code: Code<C,V,F,CR,MR,S,A,R>) -> Type:
  match code:
    case Code{family,roles,labels,formulas}: ValidParts<C,V,F,CR,MR,S,A,R,family,roles,labels,formulas>

def Endpoints(-C: Data,-V: Data,-F: Data,-CR: Data,-MR: Data,-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,+code: Code<C,V,F,CR,MR,S,A,R>) -> Type:
  Graph.ShapeValid(V,Maps(C,V,F,CR,MR,S,A,R,code),shape(C,V,F,CR,MR,S,A,R,code))

def Admission(-C: Data,-V: Data,-F: Data,-CR: Data,-MR: Data,-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,-arity: @s: S -> Graph.Shape<A(s),R(s)>,+code: Code<C,V,F,CR,MR,S,A,R>) -> Type:
  Bank.Admission(C,V,Maps(C,V,F,CR,MR,S,A,R,code),F,S,A,R,arity,shape(C,V,F,CR,MR,S,A,R,code),bank(C,V,F,CR,MR,S,A,R,code))

# Admission and endpoint observations encode the already total, typed source
# data. They are not additional family/cojoining/naming/formula invariants.
# [impl->req~clafer-mcs-metamodel~1]
type Model<-C: Data,-V: Data,-F: Data,-CR: Data,-MR: Data,-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,-arity: @s: S -> Graph.Shape<A(s),R(s)>> is Type:
  Model{+code: Code<C,V,F,CR,MR,S,A,R>,endpoints: Endpoints(C,V,F,CR,MR,S,A,R,code),bindings: Admission(C,V,F,CR,MR,S,A,R,arity,code),valid: Valid(C,V,F,CR,MR,S,A,R,code)}

# [proof->req~clafer-mcs-disciplines~1]
def family_valid(-C: Data,-V: Data,-F: Data,-CR: Data,-MR: Data,-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,+formulas: BankCode.Code<C,V,Occurrence.MapId<C,family>,F,S,A,R>,
    valid: ValidParts<C,V,F,CR,MR,S,A,R,family,roles,labels,formulas>) -> FamilyValidity.WellFormed<C,family>:
  match valid:
    case ValidParts{family_proof,cojoining,naming,formulas_proof}: family_proof

# [proof->req~clafer-mcs-disciplines~1]
def cojoining(-C: Data,-V: Data,-F: Data,-CR: Data,-MR: Data,-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,+formulas: BankCode.Code<C,V,Occurrence.MapId<C,family>,F,S,A,R>,
    valid: ValidParts<C,V,F,CR,MR,S,A,R,family,roles,labels,formulas>) -> Cojoining.Cojoining<C,V,family,roles>:
  match valid:
    case ValidParts{family_proof,cojoining,naming,formulas_proof}: cojoining

# [proof->req~clafer-mcs-disciplines~1]
def naming(-C: Data,-V: Data,-F: Data,-CR: Data,-MR: Data,-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,+formulas: BankCode.Code<C,V,Occurrence.MapId<C,family>,F,S,A,R>,
    valid: ValidParts<C,V,F,CR,MR,S,A,R,family,roles,labels,formulas>) -> Naming.Naming<C,V,CR,MR,family,roles,labels>:
  match valid:
    case ValidParts{family_proof,cojoining,naming,formulas_proof}: naming

# [proof->req~clafer-mcs-formulas~1]
def formulas_valid(-C: Data,-V: Data,-F: Data,-CR: Data,-MR: Data,-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,+formulas: BankCode.Code<C,V,Occurrence.MapId<C,family>,F,S,A,R>,
    valid: ValidParts<C,V,F,CR,MR,S,A,R,family,roles,labels,formulas>) -> Formulas.WellFormed<C,V,Occurrence.MapId<C,family>,F,S,A,R,formulas>:
  match valid:
    case ValidParts{family_proof,cojoining,naming,formulas_proof}: formulas_proof

# [impl->req~clafer-mcs-formulas~1]
def diagram(-C: Data,-V: Data,-F: Data,-CR: Data,-MR: Data,-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,+code: Code<C,V,F,CR,MR,S,A,R>,endpoints: Endpoints(C,V,F,CR,MR,S,A,R,code)) -> Diagram.Object<S,A,R,V,Maps(C,V,F,CR,MR,S,A,R,code)>:
  BankCode.diagram(C,V,Maps(C,V,F,CR,MR,S,A,R,code),F,S,A,R,shape(C,V,F,CR,MR,S,A,R,code),bank(C,V,F,CR,MR,S,A,R,code),endpoints)

# Retain the actual underlying descriptions with their declaration-image graph.
# [proof->req~clafer-mcs-metamodel~1]
def model_diagram(-C: Data,-V: Data,-F: Data,-CR: Data,-MR: Data,-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,-arity: @s: S -> Graph.Shape<A(s),R(s)>,model: Model<C,V,F,CR,MR,S,A,R,arity>) ->
    &code: Code<C,V,F,CR,MR,S,A,R> -> Diagram.Object<S,A,R,V,Maps(C,V,F,CR,MR,S,A,R,code)>:
  match model:
    case Model{code,endpoints,bindings,valid}:
      +code: Code<C,V,F,CR,MR,S,A,R> = code
      (code,diagram(C,V,F,CR,MR,S,A,R,code,endpoints))

# [proof->req~clafer-mcs-metamodel~1]
def model_valid(-C: Data,-V: Data,-F: Data,-CR: Data,-MR: Data,-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,-arity: @s: S -> Graph.Shape<A(s),R(s)>,model: Model<C,V,F,CR,MR,S,A,R,arity>) -> &code: Code<C,V,F,CR,MR,S,A,R> -> Valid(C,V,F,CR,MR,S,A,R,code):
  match model:
    case Model{code,endpoints,bindings,valid}: (code,valid)
