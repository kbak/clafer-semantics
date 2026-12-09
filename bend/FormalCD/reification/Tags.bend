import Base
import ../structure/Name.bend as Name
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/inclusion/Ambient.bend as Ambient
import ../../DPGraph/semantic/Fixture.bend as Logic

# SoSyM §6.1.3: syntax categories are distinct tags. Subclasses reuse tags.
# [impl->req~formalcd-metamodel-realization~1]
type Object<-V: Data, -E: Data, -F: Data, -S: Data> is Data:
  Vertex{+value: V}
  Arrow{+value: E}
  Formula{+value: F}
  Symbol{+value: S}
  TextValue{+value: Name.Name}

def vertex(-V: Data, -E: Data, -F: Data, -S: Data, x: V) -> Object<V,E,F,S>:
  Vertex{x}

def read_vertex(-V: Data, -E: Data, -F: Data, -S: Data, +fallback: V, x: Object<V,E,F,S>) -> V:
  match x:
    case Vertex{value}: value
    case Arrow{value}: fallback
    case Formula{value}: fallback
    case Symbol{value}: fallback
    case TextValue{value}: fallback

# [proof->req~formalcd-metamodel-realization~1]
def vertex_injective(-V: Data, -E: Data, -F: Data, -S: Data, +x: V, +y: V, same: {Vertex{x} == Vertex{y} : Object<V,E,F,S>}) -> {x == y : V}:
  Equal.cong(Object<V,E,F,S>,V,read_vertex(V,E,F,S,x),Vertex{x},Vertex{y},same)

# [proof->req~setmap-semantic-graph~1]
def vertex_valid(-V: Data, -E: Data, -F: Data, -S: Data) -> Ambient.Valid(V,Object<V,E,F,S>,Fn.Code{vertex(V,E,F,S)}):
  (x => (Vertex{x},{==}),x => y => same => vertex_injective(V,E,F,S,x,y,same))

def is_vertex(-V: Data, -E: Data, -F: Data, -S: Data, x: Object<V,E,F,S>) -> Bool:
  match x:
    case Vertex{value}: True{}
    case Arrow{value}: False{}
    case Formula{value}: False{}
    case Symbol{value}: False{}
    case TextValue{value}: False{}

def arrow(-V: Data, -E: Data, -F: Data, -S: Data, x: E) -> Object<V,E,F,S>:
  Arrow{x}

def read_arrow(-V: Data, -E: Data, -F: Data, -S: Data, +fallback: E, x: Object<V,E,F,S>) -> E:
  match x:
    case Vertex{value}: fallback
    case Arrow{value}: value
    case Formula{value}: fallback
    case Symbol{value}: fallback
    case TextValue{value}: fallback

# [proof->req~formalcd-metamodel-realization~1]
def arrow_injective(-V: Data, -E: Data, -F: Data, -S: Data, +x: E, +y: E, same: {Arrow{x} == Arrow{y} : Object<V,E,F,S>}) -> {x == y : E}:
  Equal.cong(Object<V,E,F,S>,E,read_arrow(V,E,F,S,x),Arrow{x},Arrow{y},same)

# [proof->req~setmap-semantic-graph~1]
def arrow_valid(-V: Data, -E: Data, -F: Data, -S: Data) -> Ambient.Valid(E,Object<V,E,F,S>,Fn.Code{arrow(V,E,F,S)}):
  (x => (Arrow{x},{==}),x => y => same => arrow_injective(V,E,F,S,x,y,same))

def is_arrow(-V: Data, -E: Data, -F: Data, -S: Data, x: Object<V,E,F,S>) -> Bool:
  match x:
    case Vertex{value}: False{}
    case Arrow{value}: True{}
    case Formula{value}: False{}
    case Symbol{value}: False{}
    case TextValue{value}: False{}

def formula(-V: Data, -E: Data, -F: Data, -S: Data, x: F) -> Object<V,E,F,S>:
  Formula{x}

def read_formula(-V: Data, -E: Data, -F: Data, -S: Data, +fallback: F, x: Object<V,E,F,S>) -> F:
  match x:
    case Vertex{value}: fallback
    case Arrow{value}: fallback
    case Formula{value}: value
    case Symbol{value}: fallback
    case TextValue{value}: fallback

# [proof->req~formalcd-metamodel-realization~1]
def formula_injective(-V: Data, -E: Data, -F: Data, -S: Data, +x: F, +y: F, same: {Formula{x} == Formula{y} : Object<V,E,F,S>}) -> {x == y : F}:
  Equal.cong(Object<V,E,F,S>,F,read_formula(V,E,F,S,x),Formula{x},Formula{y},same)

# [proof->req~setmap-semantic-graph~1]
def formula_valid(-V: Data, -E: Data, -F: Data, -S: Data) -> Ambient.Valid(F,Object<V,E,F,S>,Fn.Code{formula(V,E,F,S)}):
  (x => (Formula{x},{==}),x => y => same => formula_injective(V,E,F,S,x,y,same))

def is_formula(-V: Data, -E: Data, -F: Data, -S: Data, x: Object<V,E,F,S>) -> Bool:
  match x:
    case Vertex{value}: False{}
    case Arrow{value}: False{}
    case Formula{value}: True{}
    case Symbol{value}: False{}
    case TextValue{value}: False{}

def symbol(-V: Data, -E: Data, -F: Data, -S: Data, x: S) -> Object<V,E,F,S>:
  Symbol{x}

def read_symbol(-V: Data, -E: Data, -F: Data, -S: Data, +fallback: S, x: Object<V,E,F,S>) -> S:
  match x:
    case Vertex{value}: fallback
    case Arrow{value}: fallback
    case Formula{value}: fallback
    case Symbol{value}: value
    case TextValue{value}: fallback

# [proof->req~formalcd-metamodel-realization~1]
def symbol_injective(-V: Data, -E: Data, -F: Data, -S: Data, +x: S, +y: S, same: {Symbol{x} == Symbol{y} : Object<V,E,F,S>}) -> {x == y : S}:
  Equal.cong(Object<V,E,F,S>,S,read_symbol(V,E,F,S,x),Symbol{x},Symbol{y},same)

# [proof->req~setmap-semantic-graph~1]
def symbol_valid(-V: Data, -E: Data, -F: Data, -S: Data) -> Ambient.Valid(S,Object<V,E,F,S>,Fn.Code{symbol(V,E,F,S)}):
  (x => (Symbol{x},{==}),x => y => same => symbol_injective(V,E,F,S,x,y,same))

def is_symbol(-V: Data, -E: Data, -F: Data, -S: Data, x: Object<V,E,F,S>) -> Bool:
  match x:
    case Vertex{value}: False{}
    case Arrow{value}: False{}
    case Formula{value}: False{}
    case Symbol{value}: True{}
    case TextValue{value}: False{}

def text(-V: Data, -E: Data, -F: Data, -S: Data, x: Name.Name) -> Object<V,E,F,S>:
  TextValue{x}

def read_text(-V: Data, -E: Data, -F: Data, -S: Data, +fallback: Name.Name, x: Object<V,E,F,S>) -> Name.Name:
  match x:
    case Vertex{value}: fallback
    case Arrow{value}: fallback
    case Formula{value}: fallback
    case Symbol{value}: fallback
    case TextValue{value}: value

# [proof->req~formalcd-metamodel-realization~1]
def text_injective(-V: Data, -E: Data, -F: Data, -S: Data, +x: Name.Name, +y: Name.Name, same: {TextValue{x} == TextValue{y} : Object<V,E,F,S>}) -> {x == y : Name.Name}:
  Equal.cong(Object<V,E,F,S>,Name.Name,read_text(V,E,F,S,x),TextValue{x},TextValue{y},same)

# [proof->req~setmap-semantic-graph~1]
def text_valid(-V: Data, -E: Data, -F: Data, -S: Data) -> Ambient.Valid(Name.Name,Object<V,E,F,S>,Fn.Code{text(V,E,F,S)}):
  (x => (TextValue{x},{==}),x => y => same => text_injective(V,E,F,S,x,y,same))

def is_text(-V: Data, -E: Data, -F: Data, -S: Data, x: Object<V,E,F,S>) -> Bool:
  match x:
    case Vertex{value}: False{}
    case Arrow{value}: False{}
    case Formula{value}: False{}
    case Symbol{value}: False{}
    case TextValue{value}: True{}

# [proof->req~formalcd-metamodel-realization~1]
def vertex_arrow_disjoint(-V: Data, -E: Data, -F: Data, -S: Data, +x: V, +y: E, same: {Vertex{x} == Arrow{y} : Object<V,E,F,S>}) -> Empty:
  Logic.false_true(Equal.sym(Bool,True{},False{},Equal.cong(Object<V,E,F,S>,Bool,is_vertex(V,E,F,S),Vertex{x},Arrow{y},same)))

# [proof->req~formalcd-metamodel-realization~1]
def vertex_formula_disjoint(-V: Data, -E: Data, -F: Data, -S: Data, +x: V, +y: F, same: {Vertex{x} == Formula{y} : Object<V,E,F,S>}) -> Empty:
  Logic.false_true(Equal.sym(Bool,True{},False{},Equal.cong(Object<V,E,F,S>,Bool,is_vertex(V,E,F,S),Vertex{x},Formula{y},same)))

# [proof->req~formalcd-metamodel-realization~1]
def vertex_symbol_disjoint(-V: Data, -E: Data, -F: Data, -S: Data, +x: V, +y: S, same: {Vertex{x} == Symbol{y} : Object<V,E,F,S>}) -> Empty:
  Logic.false_true(Equal.sym(Bool,True{},False{},Equal.cong(Object<V,E,F,S>,Bool,is_vertex(V,E,F,S),Vertex{x},Symbol{y},same)))

# [proof->req~formalcd-metamodel-realization~1]
def vertex_text_disjoint(-V: Data, -E: Data, -F: Data, -S: Data, +x: V, +y: Name.Name, same: {Vertex{x} == TextValue{y} : Object<V,E,F,S>}) -> Empty:
  Logic.false_true(Equal.sym(Bool,True{},False{},Equal.cong(Object<V,E,F,S>,Bool,is_vertex(V,E,F,S),Vertex{x},TextValue{y},same)))

# [proof->req~formalcd-metamodel-realization~1]
def arrow_formula_disjoint(-V: Data, -E: Data, -F: Data, -S: Data, +x: E, +y: F, same: {Arrow{x} == Formula{y} : Object<V,E,F,S>}) -> Empty:
  Logic.false_true(Equal.sym(Bool,True{},False{},Equal.cong(Object<V,E,F,S>,Bool,is_arrow(V,E,F,S),Arrow{x},Formula{y},same)))

# [proof->req~formalcd-metamodel-realization~1]
def arrow_symbol_disjoint(-V: Data, -E: Data, -F: Data, -S: Data, +x: E, +y: S, same: {Arrow{x} == Symbol{y} : Object<V,E,F,S>}) -> Empty:
  Logic.false_true(Equal.sym(Bool,True{},False{},Equal.cong(Object<V,E,F,S>,Bool,is_arrow(V,E,F,S),Arrow{x},Symbol{y},same)))

# [proof->req~formalcd-metamodel-realization~1]
def arrow_text_disjoint(-V: Data, -E: Data, -F: Data, -S: Data, +x: E, +y: Name.Name, same: {Arrow{x} == TextValue{y} : Object<V,E,F,S>}) -> Empty:
  Logic.false_true(Equal.sym(Bool,True{},False{},Equal.cong(Object<V,E,F,S>,Bool,is_arrow(V,E,F,S),Arrow{x},TextValue{y},same)))

# [proof->req~formalcd-metamodel-realization~1]
def formula_symbol_disjoint(-V: Data, -E: Data, -F: Data, -S: Data, +x: F, +y: S, same: {Formula{x} == Symbol{y} : Object<V,E,F,S>}) -> Empty:
  Logic.false_true(Equal.sym(Bool,True{},False{},Equal.cong(Object<V,E,F,S>,Bool,is_formula(V,E,F,S),Formula{x},Symbol{y},same)))

# [proof->req~formalcd-metamodel-realization~1]
def formula_text_disjoint(-V: Data, -E: Data, -F: Data, -S: Data, +x: F, +y: Name.Name, same: {Formula{x} == TextValue{y} : Object<V,E,F,S>}) -> Empty:
  Logic.false_true(Equal.sym(Bool,True{},False{},Equal.cong(Object<V,E,F,S>,Bool,is_formula(V,E,F,S),Formula{x},TextValue{y},same)))

# [proof->req~formalcd-metamodel-realization~1]
def symbol_text_disjoint(-V: Data, -E: Data, -F: Data, -S: Data, +x: S, +y: Name.Name, same: {Symbol{x} == TextValue{y} : Object<V,E,F,S>}) -> Empty:
  Logic.false_true(Equal.sym(Bool,True{},False{},Equal.cong(Object<V,E,F,S>,Bool,is_symbol(V,E,F,S),Symbol{x},TextValue{y},same)))

# The empty Unicode name supplies a fixed projection off the Text tag.
# Reflection therefore needs no second evaluation of an erased name function.
# [proof->req~formalcd-naming~1]
def text_reflect(-V: Data, -E: Data, -F: Data, -S: Data, -x: Name.Name, -y: Name.Name,
                 same: {TextValue{x} == TextValue{y} : Object<V,E,F,S>}) -> {x == y : Name.Name}:
  Equal.cong(Object<V,E,F,S>,Name.Name,read_text(V,E,F,S,Name.Name{"",{==}}),TextValue{x},TextValue{y},same)
