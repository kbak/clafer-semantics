import Base
import ../../../Common/Int.bend as IntLib
import ./FilteredAggregate.bend as FA
import ./Examples.bend as Ex
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison
import ./LAWS.bend as Laws

def Laws.eval_filtered_empty(op):
  FA.eval_filtered_empty(op)

def Laws.eval_filtered_eq_guarded(op, xs):
  FA.eval_filtered_eq_guarded(op, xs)

def Laws.strict_ite_agrees_when_total(op, xs, h):
  FA.strict_ite_agrees_when_total(op, xs, h)

def Laws.strict_ite_fails_on_unselected_none(op, pre, post):
  FA.strict_ite_fails_on_any_none(op, pre, Some{False{}}, post)

def Laws.strict_ite_fails_on_vm_packing_witness():
  {==}

def Laws.filter_none_fails(op, pre, v, post):
  FA.filter_none_fails(op, pre, v, post)

def Laws.vm_packing_inverse_agrees(op, vms, s):
  FA.vm_packing_inverse_agrees(op, vms, s)

def Laws.candidate_lower_term_sound(op, p, v):
  {==}

def cons_maybe_int_congr(+h1: Maybe<&2, IntLib.Integer>, +h2: Maybe<&2, IntLib.Integer>,
    +t1: List<&2, Maybe<&2, IntLib.Integer>>, +t2: List<&2, Maybe<&2, IntLib.Integer>>,
    hh: {h1 == h2 : Maybe<&2, IntLib.Integer>},
    ht: {t1 == t2 : List<&2, Maybe<&2, IntLib.Integer>>}) ->
    {h1 <> t1 == h2 <> t2 : List<&2, Maybe<&2, IntLib.Integer>>}:
  %hh : {h1 <> t1 == _ <> t2 : List<&2, Maybe<&2, IntLib.Integer>>}
  %ht : {h1 <> t1 == h1 <> _ : List<&2, Maybe<&2, IntLib.Integer>>}
  {==}

def map_lower_eq_guarded(+op: FA.FoldOp, +xs: List<&2, FA.Entry>) ->
    {Candidate.map_lower(op, xs) == FA.map_guarded(op, xs) :
     List<&2, Maybe<&2, IntLib.Integer>>}:
  match xs:
    case Nil{}: {==}
    case FA.Entry{p, v} <> tl:
      cons_maybe_int_congr(
        Candidate.lower_term(op, p, v), FA.guarded_term(op, p, v),
        Candidate.map_lower(op, tl), FA.map_guarded(op, tl),
        Laws.candidate_lower_term_sound(op, p, v),
        map_lower_eq_guarded(op, tl))

def Laws.candidate_lower_eq_filtered(op, xs):
  Equal.trans(Maybe<&2, IntLib.Integer>,
    Candidate.lower_filtered(op, xs),
    FA.eval_guarded_fold(op, xs),
    FA.eval_filtered(op, xs),
    Equal.cong(List<&2, Maybe<&2, IntLib.Integer>>, Maybe<&2, IntLib.Integer>,
      occs => FA.eval_fold(op, occs),
      Candidate.map_lower(op, xs), FA.map_guarded(op, xs),
      map_lower_eq_guarded(op, xs)),
    Equal.sym(Maybe<&2, IntLib.Integer>,
      FA.eval_filtered(op, xs), FA.eval_guarded_fold(op, xs),
      FA.eval_filtered_eq_guarded(op, xs)))

def Laws.observations():
  {==}

def main() -> List<&2, Nat>:
  Comparison.main()
