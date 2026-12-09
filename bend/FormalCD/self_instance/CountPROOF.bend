import Base
import ./CountLAWS.bend as Laws
import ./Carriers.bend as ImplCarriers
import ./Counts.bend as ImplCounts

def Laws.carriers_vertex_action(n):
  ImplCarriers.vertex_action(n)

def Laws.carriers_arrow_action(e):
  ImplCarriers.arrow_action(e)

def Laws.carriers_args_action():
  ImplCarriers.args_action()

def Laws.carriers_formula_index_formula(i):
  ImplCarriers.formula_index_formula(i)

def Laws.carriers_formula_formula_index(f):
  ImplCarriers.formula_formula_index(f)

def Laws.carriers_formula_embedding(d):
  ImplCarriers.formula_embedding(d)

def Laws.carriers_occurrence_from(h):
  ImplCarriers.occurrence_from(h)

def Laws.carriers_from_occurrence_roundtrip(h):
  ImplCarriers.from_occurrence_roundtrip(h)

def Laws.carriers_argument_owner(d,a):
  ImplCarriers.argument_owner(d,a)

def Laws.carriers_argument_target(d,a):
  ImplCarriers.argument_target(d,a)

def Laws.carriers_argument_identity(h):
  ImplCarriers.argument_identity(h)

def Laws.carriers_so_source(e):
  ImplCarriers.so_source(e)

def Laws.carriers_so_target(e):
  ImplCarriers.so_target(e)

def Laws.carriers_ta_source(e):
  ImplCarriers.ta_source(e)

def Laws.carriers_ta_target(e):
  ImplCarriers.ta_target(e)

def Laws.carriers_formula_surjective(f):
  ImplCarriers.formula_surjective(f)

def Laws.carriers_formula_injective(i,j,same):
  ImplCarriers.formula_injective(i,j,same)

def Laws.counts_position_from(p):
  ImplCounts.position_from(p)

def Laws.counts_from_position_roundtrip(h):
  ImplCounts.from_position_roundtrip(h)

def Laws.counts_position_index_position(i):
  ImplCounts.position_index_position(i)

def Laws.counts_position_position_index(p):
  ImplCounts.position_position_index(p)

def Laws.counts_argument_index_argument(i):
  ImplCounts.argument_index_argument(i)

def Laws.counts_argument_argument_index(h):
  ImplCounts.argument_argument_index(h)

def Laws.counts_thirty_formulas():
  ImplCounts.thirty_formulas()

def Laws.counts_forty_six_arguments():
  ImplCounts.forty_six_arguments()

def Laws.counts_argument_surjective(h):
  ImplCounts.argument_surjective(h)

def Laws.counts_argument_injective(i,j,same):
  ImplCounts.argument_injective(i,j,same)

def Laws.counts_formula_at(i):
  ImplCounts.formula_at(i)

def Laws.counts_argument_at(i):
  ImplCounts.argument_at(i)

def main() -> Nat:
  Zero{}
