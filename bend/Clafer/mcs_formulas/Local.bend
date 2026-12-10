import Base
import ./LocalBinding.bend as LocalBinding
import ./Code.bend as BankCode
import ../mcs_family/Family.bend as Family
import ../mcs_family/Roles.bend as Roles
import ../mcs_family/Occurrence.bend as Occurrence
import ../shape/Recipe.bend as Recipe
import ../shape_diagram/Declarations.bend as ShapeDeclarations
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../../FormalCD/vocabulary/FormulaEquality.bend as Equality
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram

# SoSyM Figure 23; Clafer.MCS.Roles.localDiagram/local_declared.
# This is the whole local declaration image, independently of the chosen MCS
# formula bank. Both arity actions and all repeated arrows are retained.
# [impl->req~clafer-mcs-formulas~1]
type Entry<-C: Data,-V: Data,-family: Family.Code<C>,-roles: Roles.Code<C,V,family>,-c: C,-row: Family.Row<C>,-same: LocalBinding.RowAt(C,family,c,row),-query: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,V,Occurrence.MapId<C,family>>> is Type:
  Entry{+original: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row))>,member: ShapeDeclarations.Entry<Family.shape(C,row),original>,
    equal: Formula.Same(Builtin.Symbol,Arity.vertices,Arity.edges,V,Occurrence.MapId<C,family>,Formula.translate(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),V,Occurrence.MapId<C,family>,original,LocalBinding.binding(C,V,family,roles,c,row,same)),query)}

def declarations(-C: Data,-V: Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+c: C,+row: Family.Row<C>,+same: LocalBinding.RowAt(C,family,c,row),p: Builtin.Symbol,binding: Graph.Code<Arity.vertices(p),Arity.edges(p),V,Occurrence.MapId<C,family>>) -> Type:
  Entry<C,V,family,roles,c,row,same,Formula.Formula{p,binding}>

# [proof->req~clafer-mcs-formulas~1]
def contains(-C: Data,-V: Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+c: C,+row: Family.Row<C>,+same: LocalBinding.RowAt(C,family,c,row),+original: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row))>,member: ShapeDeclarations.Entry<Family.shape(C,row),original>) -> Entry<C,V,family,roles,c,row,same,Formula.translate(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),V,Occurrence.MapId<C,family>,original,LocalBinding.binding(C,V,family,roles,c,row,same))>:
  Entry{original,member,Formula.refl(Builtin.Symbol,Arity.vertices,Arity.edges,V,Occurrence.MapId<C,family>,Formula.translate(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),V,Occurrence.MapId<C,family>,original,LocalBinding.binding(C,V,family,roles,c,row,same)))}

# [proof->req~clafer-mcs-formulas~1]
def respects(-C: Data,-V: Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+c: C,+row: Family.Row<C>,+same: LocalBinding.RowAt(C,family,c,row),+p: Builtin.Symbol,+first: Graph.Code<Arity.vertices(p),Arity.edges(p),V,Occurrence.MapId<C,family>>,+second: Graph.Code<Arity.vertices(p),Arity.edges(p),V,Occurrence.MapId<C,family>>,
    equal: Graph.Same(Arity.vertices(p),Arity.edges(p),V,Occurrence.MapId<C,family>,first,second),member: declarations(C,V,family,roles,c,row,same,p,first)) -> declarations(C,V,family,roles,c,row,same,p,second):
  match member:
    case Entry{original,member,original_equal}:
      +original: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row))> = original
      Entry{original,member,Equality.trans(Builtin.Symbol,Arity.vertices,Arity.edges,V,Occurrence.MapId<C,family>,Formula.translate(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),V,Occurrence.MapId<C,family>,original,LocalBinding.binding(C,V,family,roles,c,row,same)),Formula.Formula{p,first},Formula.Formula{p,second},original_equal,({==},equal))}

# [impl->req~clafer-mcs-formulas~1]
def diagram(-C: Data,-V: Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+c: C,+row: Family.Row<C>,+same: LocalBinding.RowAt(C,family,c,row),endpoints: Graph.ShapeValid(V,Occurrence.MapId<C,family>,Roles.graph(C,V,family,roles))) -> Diagram.Object<Builtin.Symbol,Arity.vertices,Arity.edges,V,Occurrence.MapId<C,family>>:
  Diagram.Object{Roles.graph(C,V,family,roles),endpoints,declarations(C,V,family,roles,c,row,same),respects(C,V,family,roles,c,row,same)}

# [proof->req~clafer-mcs-formulas~1]
def translate_valid(-C: Data,-V: Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+c: C,+row: Family.Row<C>,+same: LocalBinding.RowAt(C,family,c,row),+original: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row))>,valid: Formula.Valid(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),Recipe.graph(Family.shape(C,row)),original),live: Roles.Live(C,V,family,roles)) -> Formula.Valid(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,V,Occurrence.MapId<C,family>,Roles.graph(C,V,family,roles),Formula.translate(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),V,Occurrence.MapId<C,family>,original,LocalBinding.binding(C,V,family,roles,c,row,same))):
  match original:
    case Formula.Formula{p,binding}:
      Graph.valid_compose(Arity.vertices(p),Arity.edges(p),Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),V,Occurrence.MapId<C,family>,Arity.shape(p),Recipe.graph(Family.shape(C,row)),Roles.graph(C,V,family,roles),
        binding,LocalBinding.binding(C,V,family,roles,c,row,same),valid,LocalBinding.valid(C,V,family,roles,c,row,same,live))

# The typed source formula already supplies complete graph validity. No
# target-model or chosen-bank completeness premise is hidden in this image.
# [proof->req~clafer-mcs-formulas~1]
def local_declared(-C: Data,-V: Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+c: C,+row: Family.Row<C>,+same: LocalBinding.RowAt(C,family,c,row),+original: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row))>,valid: Formula.Valid(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),Recipe.graph(Family.shape(C,row)),original),member: ShapeDeclarations.Entry<Family.shape(C,row),original>,live: Roles.Live(C,V,family,roles)) -> Diagram.Declared(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,V,Occurrence.MapId<C,family>,Roles.graph(C,V,family,roles),declarations(C,V,family,roles,c,row,same),Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,V,Occurrence.MapId<C,family>,Formula.translate(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),V,Occurrence.MapId<C,family>,original,LocalBinding.binding(C,V,family,roles,c,row,same))),Formula.binding(Builtin.Symbol,Arity.vertices,Arity.edges,V,Occurrence.MapId<C,family>,Formula.translate(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),V,Occurrence.MapId<C,family>,original,LocalBinding.binding(C,V,family,roles,c,row,same)))):
  match original:
    case Formula.Formula{p,binding}:
      (translate_valid(C,V,family,roles,c,row,same,Formula.Formula{p,binding},valid,live),contains(C,V,family,roles,c,row,same,Formula.Formula{p,binding},member))

# [proof->req~clafer-mcs-formulas~1]
def indexed(-C: Data,-V: Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+c: C,+row: Family.Row<C>,+same: LocalBinding.RowAt(C,family,c,row),+item: ShapeDeclarations.Declaration<Family.shape(C,row)>,live: Roles.Live(C,V,family,roles)) -> Diagram.Declared(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,V,Occurrence.MapId<C,family>,Roles.graph(C,V,family,roles),declarations(C,V,family,roles,c,row,same),Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,V,Occurrence.MapId<C,family>,Formula.translate(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),V,Occurrence.MapId<C,family>,ShapeDeclarations.declaration(Family.shape(C,row),item),LocalBinding.binding(C,V,family,roles,c,row,same))),Formula.binding(Builtin.Symbol,Arity.vertices,Arity.edges,V,Occurrence.MapId<C,family>,Formula.translate(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),V,Occurrence.MapId<C,family>,ShapeDeclarations.declaration(Family.shape(C,row),item),LocalBinding.binding(C,V,family,roles,c,row,same)))):
  local_declared(C,V,family,roles,c,row,same,ShapeDeclarations.declaration(Family.shape(C,row),item),ShapeDeclarations.valid(Family.shape(C,row),item),ShapeDeclarations.indexed(Family.shape(C,row),item),live)
