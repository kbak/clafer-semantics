import Base
import ./Shape.bend as Shape
import ./Vocabulary.bend as Meta
import ./Declarations.bend as Declarations
import ../vocabulary/Extension.bend as Extension
import ../vocabulary/Formula.bend as Formula
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ./Candidate.bend as Candidate
import ./Observation.bend as Observation
import ../structure/Arrow.bend as Arrow
import ../../DPGraph/semantic/Fixture.bend as Logic

def selected_absent(+choice: Bool, selected: {choice == True{} : Bool}) ->
    Fn.Same(Unit,Bool,Observation.observe(Declarations.args_formula(choice)),Fn.Code{x => False{}}):
  match choice:
    case True{}: x => {==}
    case False{}: Logic.absurd(Fn.Same(Unit,Bool,Observation.observe(Declarations.args_formula(False{})),Fn.Code{x => False{}}),Logic.false_true(selected))

def table_absent(+d: Declarations.Declaration, selected: {Candidate.total() == True{} : Bool}) ->
    Fn.Same(Unit,Bool,Observation.observe(Declarations.declaration(d)),Fn.Code{x => False{}}):
  match d:
    case Declarations.PredefStrIn{}: x => {==}
    case Declarations.ClassIn{}: x => {==}
    case Declarations.MapIn{}: x => {==}
    case Declarations.PredefIn{}: x => {==}
    case Declarations.SingIn{}: x => {==}
    case Declarations.DomIn{}: x => {==}
    case Declarations.InclIn{}: x => {==}
    case Declarations.NameSet{}: x => {==}
    case Declarations.PredefNameSet{}: x => {==}
    case Declarations.SoSet{}: x => {==}
    case Declarations.TaSet{}: x => {==}
    case Declarations.PredSet{}: x => {==}
    case Declarations.NameTotal{}: x => {==}
    case Declarations.NameSingle{}: x => {==}
    case Declarations.PredefNameTotal{}: x => {==}
    case Declarations.PredefNameSingle{}: x => {==}
    case Declarations.SoTotal{}: x => {==}
    case Declarations.SoSingle{}: x => {==}
    case Declarations.TaTotal{}: x => {==}
    case Declarations.TaSingle{}: x => {==}
    case Declarations.ArgsTotal{}:
      selected_absent(Candidate.total(),selected)
    case Declarations.PredTotal{}: x => {==}
    case Declarations.PredSingle{}: x => {==}
    case Declarations.ClassifiersCover{}: x => {==}
    case Declarations.ClassifiersDisjoint{}: x => {==}
    case Declarations.PredefinedCover{}: x => {==}
    case Declarations.PredefinedDisjoint{}: x => {==}
    case Declarations.LiteralKey{}: x => {==}
    case Declarations.Nd{}: x => {==}
    case Declarations.Ad{}: x => {==}

# This theorem rules out the actual edge identity, not merely an endpoint pair.
# [proof->req~formalcd-metamodel-shape~1]
def no_args_set(selected: {Candidate.total() == True{} : Bool}, member: Declarations.Entry<Declarations.args_formula(False{})>) -> Empty:
  match member:
    case Declarations.Member{d,same}:
      Logic.false_true(Fn.trans(Unit,Bool,Fn.Code{x => False{}},Observation.observe(Declarations.declaration(d)),Observation.observe(Declarations.args_formula(False{})),
        Fn.sym(Unit,Bool,Observation.observe(Declarations.declaration(d)),Fn.Code{x => False{}},table_absent(d,selected)),
        Observation.respects(Declarations.declaration(d),Declarations.args_formula(False{}),same))(Unit{}))

def selected_formula(+choice: Bool, selected: {choice == True{} : Bool}) ->
    Formula.Same(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,Declarations.args_formula(choice),Declarations.args_formula(True{})):
  match choice:
    case True{}: Formula.refl(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,Declarations.args_formula(True{}))
    case False{}: Logic.absurd(Formula.Same(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,Declarations.args_formula(False{}),Declarations.args_formula(True{})),Logic.false_true(selected))

# [proof->req~formalcd-metamodel-shape~1]
def args_total(selected: {Candidate.total() == True{} : Bool}) -> Declarations.Entry<Declarations.args_formula(True{})>:
  Declarations.Member{Declarations.ArgsTotal{},selected_formula(Candidate.total(),selected)}
