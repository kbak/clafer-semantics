import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Fin.bend as FinLib
import ../../Core/MCS.bend as MCS
import ../TracesLifetime/Trace.bend as Trace
import ../TracesLifetime/Lifetime.bend as Lifetime
import ../FormulasIntegers/Environment.bend as Environment
import ../FormulasIntegers/Formula.bend as Formula
import ../FormulasIntegers/NormLower.bend as NormLower
import ../Observation/Partial.bend as Partial
import ../Patterns/Transitions.bend as Transitions
import ../Patterns/Patterns.bend as Patterns
import ./Lasso.bend as Lasso
import ./FiniteEval.bend as FiniteEval

# Strict partial formula-program verification and full finite-model composition
# (Clafer/Behavioral/{FinitePartial,Composition,FiniteComposition}.lean,
# Clafer/Behavioral.lean; Juodisius et al. §5, pinned errata T1/T6/T7/T10/T12).

# ---------------------------------------------------------------------------
# Section 1: Data types (ProgVerdict, FormulaProgram, FiniteConstraint, FiniteModel)
# ---------------------------------------------------------------------------

# [impl->req~behavioral-qualification~1]
type ProgVerdict is Data:
  ProgUndefined{}
  ProgViolated{}
  ProgSatisfied{}

# [impl->req~behavioral-qualification~1]
def prog_verdict_eq(+a: ProgVerdict, +b: ProgVerdict) -> Bool:
  match a b:
    case ProgUndefined{} ProgUndefined{}: True{}
    case ProgViolated{} ProgViolated{}: True{}
    case ProgSatisfied{} ProgSatisfied{}: True{}
    case _ _: False{}

# Compiled partial formula program separating strict domain obligation from value truth.
# [impl->req~behavioral-qualification~1]
type FormulaProgram is Data:
  Prog{
    +domain_core: Formula.CoreFormula,
    +value_core: Formula.CoreFormula
  }

def prog_domain(p: FormulaProgram) -> Formula.CoreFormula:
  match p:
    case Prog{d, _}: d

def prog_value(p: FormulaProgram) -> Formula.CoreFormula:
  match p:
    case Prog{_, v}: v

# [impl->req~behavioral-qualification~1]
type FiniteConstraint<-nc: Nat> is Data:
  FCRoot{+prog: FormulaProgram}
  FCNested{+decl: FinLib.At(nc), +prog: FormulaProgram}

# [impl->req~behavioral-qualification~1]
type FiniteModel<-nc: Nat> is Data:
  FiniteModel{
    +core: MCS.EffectiveCore<nc>,
    +constraints: List<&2, FiniteConstraint<nc>>
  }

def model_core(-nc: Nat, m: FiniteModel<nc>) -> MCS.EffectiveCore<nc>:
  match m:
    case FiniteModel{c, _}: c

def model_constraints(-nc: Nat, m: FiniteModel<nc>) -> List<&2, FiniteConstraint<nc>>:
  match m:
    case FiniteModel{_, cs}: cs

# ---------------------------------------------------------------------------
# Section 2: Partial formula program compilation, checker, mutant, and model checker
# ---------------------------------------------------------------------------

# Separates strict definedness core from lowered value core over Partial.checked_ctx.
# [impl->req~behavioral-qualification~1]
# [impl->req~behavioral-past-verification~1]
def program_of_pformula(+f: Partial.PFormula) -> FormulaProgram:
  Prog{Partial.domain_core(f), Partial.lowered_value_core(f)}

# Wraps a total SourceFormula lowering as a FormulaProgram with trivial domain CTruth.
# [impl->req~behavioral-qualification~1]
def program_of_total_source(+f: Formula.SourceFormula) -> FormulaProgram:
  Prog{Formula.CTruth{}, NormLower.lower(f)}

def verdict_of_dom_val(+dom: Bool, +val: Bool) -> ProgVerdict:
  match dom val:
    case False{} _: ProgUndefined{}
    case True{} True{}: ProgSatisfied{}
    case True{} False{}: ProgViolated{}

def bool_to_prog_verdict(+val: Bool) -> ProgVerdict:
  match val:
    case True{}: ProgSatisfied{}
    case False{}: ProgViolated{}

# Strict partial program checker over Partial.checked_ctx(pctx).
# [impl->req~behavioral-qualification~1]
# [impl->req~behavioral-past-verification~1]
def program_check(+nc: Nat, +nu: Nat, +last: Nat,
    +pctx: Partial.PartCtx<nc, nu, last>,
    +prog: FormulaProgram,
    +env: Environment.ListEnv<nu>, +t: Nat) -> ProgVerdict:
  +ctx = Partial.checked_ctx(nc, nu, last, pctx)
  verdict_of_dom_val(
    FiniteEval.eval_core_machine(nc, nu, last, ctx, env, prog_domain(prog), t),
    FiniteEval.eval_core_machine(nc, nu, last, ctx, env, prog_value(prog), t))

# Buggy truth-only mutant checker (for Candidate.bend mutation gate):
# ignores domain_core and evaluates only value_core (never returns ProgUndefined).
# [impl->req~behavioral-qualification~1]
def program_check_truth_only(+nc: Nat, +nu: Nat, +last: Nat,
    +pctx: Partial.PartCtx<nc, nu, last>,
    +prog: FormulaProgram,
    +env: Environment.ListEnv<nu>, +t: Nat) -> ProgVerdict:
  +ctx = Partial.checked_ctx(nc, nu, last, pctx)
  bool_to_prog_verdict(
    FiniteEval.eval_core_machine(nc, nu, last, ctx, env, prog_value(prog), t))

# Evaluates a single root or nested finite constraint across all live occurrences and all t : Nat.
# [impl->req~behavioral-qualification~1]
# [impl->req~behavioral-past-verification~1]
def constraint_check(+nc: Nat, +nu: Nat, +last: Nat,
    +pctx: Partial.PartCtx<nc, nu, last>,
    +fc: FiniteConstraint<nc>) -> Bool:
  match fc:
    case FCRoot{prog}:
      +ctx = Partial.checked_ctx(nc, nu, last, pctx)
      +root = Trace.ids_root(nc, nu, Trace.trace_ids(nc, nu, last, Partial.part_trace(nc, nu, last, pctx)))
      Bool.and(
        FiniteEval.attached_for_obj(nc, nu, last, ctx, root, prog_domain(prog)),
        FiniteEval.attached_for_obj(nc, nu, last, ctx, root, prog_value(prog)))
    case FCNested{decl, prog}:
      +ctx = Partial.checked_ctx(nc, nu, last, pctx)
      Bool.and(
        FiniteEval.attached_finite(nc, nu, last, ctx, decl, prog_domain(prog)),
        FiniteEval.attached_finite(nc, nu, last, ctx, decl, prog_value(prog)))

# Conjunction of finite constraints across a constraint inventory.
# [impl->req~behavioral-qualification~1]
def body_check(+nc: Nat, +nu: Nat, +last: Nat,
    +pctx: Partial.PartCtx<nc, nu, last>,
    +cs: List<&2, FiniteConstraint<nc>>) -> Bool:
  match cs:
    case Nil{}: True{}
    case c <> rest:
      Bool.and(constraint_check(nc, nu, last, pctx, c),
        body_check(nc, nu, last, pctx, rest))

# Top-level finite behavioral model checker (structural S6 admission + behavioral body).
# [impl->req~behavioral-qualification~1]
# [impl->req~behavioral-structural-boundary~1]
def common_check(+nc: Nat, +nu: Nat, +last: Nat,
    +m: FiniteModel<nc>, +pctx: Partial.PartCtx<nc, nu, last>) -> Bool:
  Bool.and(
    Lasso.lasso_checks(nc, nu, last, model_core(nc, m), Partial.part_trace(nc, nu, last, pctx)),
    body_check(nc, nu, last, pctx, model_constraints(nc, m)))

# ---------------------------------------------------------------------------
# Section 3: Law 19 (checked_obs_and_program_agrees)
# ---------------------------------------------------------------------------

def verdict_undef_step(+d: Bool, +v: Bool) ->
    {prog_verdict_eq(verdict_of_dom_val(d, v), ProgUndefined{}) == Bool.not(d) : Bool}:
  match d v:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def verdict_sat_step(+d: Bool, +v: Bool) ->
    {prog_verdict_eq(verdict_of_dom_val(d, v), ProgSatisfied{}) == Bool.and(d, v) : Bool}:
  match d v:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def verdict_viol_step(+d: Bool, +v: Bool) ->
    {prog_verdict_eq(verdict_of_dom_val(d, v), ProgViolated{}) == Bool.and(d, Bool.not(v)) : Bool}:
  match d v:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

# [proof->req~behavioral-qualification~1]
def program_check_undefined_eq(+nc: Nat, +nu: Nat, +last: Nat,
    +pctx: Partial.PartCtx<nc, nu, last>, +prog: FormulaProgram,
    +env: Environment.ListEnv<nu>, +t: Nat) ->
    {prog_verdict_eq(program_check(nc, nu, last, pctx, prog, env, t), ProgUndefined{}) ==
     Bool.not(FiniteEval.eval_core_machine(nc, nu, last,
       Partial.checked_ctx(nc, nu, last, pctx), env, prog_domain(prog), t)) : Bool}:
  +ctx = Partial.checked_ctx(nc, nu, last, pctx)
  verdict_undef_step(
    FiniteEval.eval_core_machine(nc, nu, last, ctx, env, prog_domain(prog), t),
    FiniteEval.eval_core_machine(nc, nu, last, ctx, env, prog_value(prog), t))

# [proof->req~behavioral-qualification~1]
def program_check_satisfied_eq(+nc: Nat, +nu: Nat, +last: Nat,
    +pctx: Partial.PartCtx<nc, nu, last>, +prog: FormulaProgram,
    +env: Environment.ListEnv<nu>, +t: Nat) ->
    {prog_verdict_eq(program_check(nc, nu, last, pctx, prog, env, t), ProgSatisfied{}) ==
     Bool.and(
       FiniteEval.eval_core_machine(nc, nu, last,
         Partial.checked_ctx(nc, nu, last, pctx), env, prog_domain(prog), t),
       FiniteEval.eval_core_machine(nc, nu, last,
         Partial.checked_ctx(nc, nu, last, pctx), env, prog_value(prog), t)) : Bool}:
  +ctx = Partial.checked_ctx(nc, nu, last, pctx)
  verdict_sat_step(
    FiniteEval.eval_core_machine(nc, nu, last, ctx, env, prog_domain(prog), t),
    FiniteEval.eval_core_machine(nc, nu, last, ctx, env, prog_value(prog), t))

# [proof->req~behavioral-qualification~1]
def program_check_violated_eq(+nc: Nat, +nu: Nat, +last: Nat,
    +pctx: Partial.PartCtx<nc, nu, last>, +prog: FormulaProgram,
    +env: Environment.ListEnv<nu>, +t: Nat) ->
    {prog_verdict_eq(program_check(nc, nu, last, pctx, prog, env, t), ProgViolated{}) ==
     Bool.and(
       FiniteEval.eval_core_machine(nc, nu, last,
         Partial.checked_ctx(nc, nu, last, pctx), env, prog_domain(prog), t),
       Bool.not(FiniteEval.eval_core_machine(nc, nu, last,
         Partial.checked_ctx(nc, nu, last, pctx), env, prog_value(prog), t))) : Bool}:
  +ctx = Partial.checked_ctx(nc, nu, last, pctx)
  verdict_viol_step(
    FiniteEval.eval_core_machine(nc, nu, last, ctx, env, prog_domain(prog), t),
    FiniteEval.eval_core_machine(nc, nu, last, ctx, env, prog_value(prog), t))

# [proof->req~behavioral-qualification~1]
def program_check_undefined_sound(+nc: Nat, +nu: Nat, +last: Nat,
    +pctx: Partial.PartCtx<nc, nu, last>, +prog: FormulaProgram,
    +env: Environment.ListEnv<nu>, +t: Nat,
    +h: {program_check(nc, nu, last, pctx, prog, env, t) == ProgUndefined{} : ProgVerdict}) ->
    {FiniteEval.eval_core_machine(nc, nu, last,
       Partial.checked_ctx(nc, nu, last, pctx), env, prog_domain(prog), t) == False{} : Bool}:
  +ctx = Partial.checked_ctx(nc, nu, last, pctx)
  +d = FiniteEval.eval_core_machine(nc, nu, last, ctx, env, prog_domain(prog), t)
  Logic.not_true_to_false(d,
    Equal.trans(Bool, Bool.not(d),
      prog_verdict_eq(program_check(nc, nu, last, pctx, prog, env, t), ProgUndefined{}), True{},
      Equal.sym(Bool,
        prog_verdict_eq(program_check(nc, nu, last, pctx, prog, env, t), ProgUndefined{}),
        Bool.not(d), program_check_undefined_eq(nc, nu, last, pctx, prog, env, t)),
      Equal.cong(ProgVerdict, Bool, v => prog_verdict_eq(v, ProgUndefined{}),
        program_check(nc, nu, last, pctx, prog, env, t), ProgUndefined{}, h)))

# [proof->req~behavioral-qualification~1]
def program_check_undefined_complete(+nc: Nat, +nu: Nat, +last: Nat,
    +pctx: Partial.PartCtx<nc, nu, last>, +prog: FormulaProgram,
    +env: Environment.ListEnv<nu>, +t: Nat,
    +hd: {FiniteEval.eval_core_machine(nc, nu, last,
            Partial.checked_ctx(nc, nu, last, pctx), env, prog_domain(prog), t) == False{} : Bool}) ->
    {program_check(nc, nu, last, pctx, prog, env, t) == ProgUndefined{} : ProgVerdict}:
  +ctx = Partial.checked_ctx(nc, nu, last, pctx)
  +v = FiniteEval.eval_core_machine(nc, nu, last, ctx, env, prog_value(prog), t)
  Equal.cong(Bool, ProgVerdict, d => verdict_of_dom_val(d, v),
    FiniteEval.eval_core_machine(nc, nu, last, ctx, env, prog_domain(prog), t), False{}, hd)

# [proof->req~behavioral-qualification~1]
def program_check_satisfied_sound(+nc: Nat, +nu: Nat, +last: Nat,
    +pctx: Partial.PartCtx<nc, nu, last>, +prog: FormulaProgram,
    +env: Environment.ListEnv<nu>, +t: Nat,
    +h: {program_check(nc, nu, last, pctx, prog, env, t) == ProgSatisfied{} : ProgVerdict}) ->
    Logic.And(
      {FiniteEval.eval_core_machine(nc, nu, last,
         Partial.checked_ctx(nc, nu, last, pctx), env, prog_domain(prog), t) == True{} : Bool},
      {FiniteEval.eval_core_machine(nc, nu, last,
         Partial.checked_ctx(nc, nu, last, pctx), env, prog_value(prog), t) == True{} : Bool}):
  +ctx = Partial.checked_ctx(nc, nu, last, pctx)
  +d = FiniteEval.eval_core_machine(nc, nu, last, ctx, env, prog_domain(prog), t)
  +v = FiniteEval.eval_core_machine(nc, nu, last, ctx, env, prog_value(prog), t)
  +hb = Equal.trans(Bool, Bool.and(d, v),
    prog_verdict_eq(program_check(nc, nu, last, pctx, prog, env, t), ProgSatisfied{}), True{},
    Equal.sym(Bool,
      prog_verdict_eq(program_check(nc, nu, last, pctx, prog, env, t), ProgSatisfied{}),
      Bool.and(d, v), program_check_satisfied_eq(nc, nu, last, pctx, prog, env, t)),
    Equal.cong(ProgVerdict, Bool, r => prog_verdict_eq(r, ProgSatisfied{}),
      program_check(nc, nu, last, pctx, prog, env, t), ProgSatisfied{}, h))
  (Logic.and_left(d, v, hb), Logic.and_right(d, v, hb))

# [proof->req~behavioral-qualification~1]
def program_check_satisfied_complete(+nc: Nat, +nu: Nat, +last: Nat,
    +pctx: Partial.PartCtx<nc, nu, last>, +prog: FormulaProgram,
    +env: Environment.ListEnv<nu>, +t: Nat,
    +hd: {FiniteEval.eval_core_machine(nc, nu, last,
            Partial.checked_ctx(nc, nu, last, pctx), env, prog_domain(prog), t) == True{} : Bool},
    +hv: {FiniteEval.eval_core_machine(nc, nu, last,
            Partial.checked_ctx(nc, nu, last, pctx), env, prog_value(prog), t) == True{} : Bool}) ->
    {program_check(nc, nu, last, pctx, prog, env, t) == ProgSatisfied{} : ProgVerdict}:
  +ctx = Partial.checked_ctx(nc, nu, last, pctx)
  FiniteEval.bin_congr(Bool, Bool, ProgVerdict,
    FiniteEval.eval_core_machine(nc, nu, last, ctx, env, prog_domain(prog), t), True{},
    FiniteEval.eval_core_machine(nc, nu, last, ctx, env, prog_value(prog), t), True{},
    hd, hv, d => v => verdict_of_dom_val(d, v))

# [proof->req~behavioral-qualification~1]
def program_check_violated_sound(+nc: Nat, +nu: Nat, +last: Nat,
    +pctx: Partial.PartCtx<nc, nu, last>, +prog: FormulaProgram,
    +env: Environment.ListEnv<nu>, +t: Nat,
    +h: {program_check(nc, nu, last, pctx, prog, env, t) == ProgViolated{} : ProgVerdict}) ->
    Logic.And(
      {FiniteEval.eval_core_machine(nc, nu, last,
         Partial.checked_ctx(nc, nu, last, pctx), env, prog_domain(prog), t) == True{} : Bool},
      {FiniteEval.eval_core_machine(nc, nu, last,
         Partial.checked_ctx(nc, nu, last, pctx), env, prog_value(prog), t) == False{} : Bool}):
  +ctx = Partial.checked_ctx(nc, nu, last, pctx)
  +d = FiniteEval.eval_core_machine(nc, nu, last, ctx, env, prog_domain(prog), t)
  +v = FiniteEval.eval_core_machine(nc, nu, last, ctx, env, prog_value(prog), t)
  +hb = Equal.trans(Bool, Bool.and(d, Bool.not(v)),
    prog_verdict_eq(program_check(nc, nu, last, pctx, prog, env, t), ProgViolated{}), True{},
    Equal.sym(Bool,
      prog_verdict_eq(program_check(nc, nu, last, pctx, prog, env, t), ProgViolated{}),
      Bool.and(d, Bool.not(v)), program_check_violated_eq(nc, nu, last, pctx, prog, env, t)),
    Equal.cong(ProgVerdict, Bool, r => prog_verdict_eq(r, ProgViolated{}),
      program_check(nc, nu, last, pctx, prog, env, t), ProgViolated{}, h))
  (Logic.and_left(d, Bool.not(v), hb),
    Logic.not_true_to_false(v, Logic.and_right(d, Bool.not(v), hb)))

# [proof->req~behavioral-qualification~1]
def program_check_violated_complete(+nc: Nat, +nu: Nat, +last: Nat,
    +pctx: Partial.PartCtx<nc, nu, last>, +prog: FormulaProgram,
    +env: Environment.ListEnv<nu>, +t: Nat,
    +hd: {FiniteEval.eval_core_machine(nc, nu, last,
            Partial.checked_ctx(nc, nu, last, pctx), env, prog_domain(prog), t) == True{} : Bool},
    +hv: {FiniteEval.eval_core_machine(nc, nu, last,
            Partial.checked_ctx(nc, nu, last, pctx), env, prog_value(prog), t) == False{} : Bool}) ->
    {program_check(nc, nu, last, pctx, prog, env, t) == ProgViolated{} : ProgVerdict}:
  +ctx = Partial.checked_ctx(nc, nu, last, pctx)
  FiniteEval.bin_congr(Bool, Bool, ProgVerdict,
    FiniteEval.eval_core_machine(nc, nu, last, ctx, env, prog_domain(prog), t), True{},
    FiniteEval.eval_core_machine(nc, nu, last, ctx, env, prog_value(prog), t), False{},
    hd, hv, d => v => verdict_of_dom_val(d, v))

# On of_total_ctx(ctx), domain_core holds for PAtom and PTruth, and CTruth domain never yields ProgUndefined.
# [proof->req~behavioral-qualification~1]
def domain_core_patom_of_total(+nc: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<nc, nu, last>, +env: Environment.ListEnv<nu>, +id: Nat, +t: Nat) ->
    {FiniteEval.eval_core_machine(nc, nu, last,
       Partial.checked_ctx(nc, nu, last, Partial.of_total_ctx(nc, nu, last, ctx)),
       env, Partial.domain_core(Partial.PAtom{id}), t) == True{} : Bool}:
  +pctx = Partial.of_total_ctx(nc, nu, last, ctx)
  +cctx = Partial.checked_ctx(nc, nu, last, pctx)
  +lp = Trace.trace_loop(nc, nu, last, Formula.obs_trace(nc, nu, last, ctx))
  +atbl = Formula.obs_atom_tbl(nc, nu, last, ctx)
  +dtbl = Formula.obs_dom_tbl(nc, nu, last, ctx)
  +la = Partial.lift_some_atoms(last, atbl)
  +ld = Partial.lift_some_doms(nu, last, dtbl)
  +hsig = Equal.trans(Lifetime.Sig(last),
    Formula.nth_sig(last, Partial.build_checked_atoms(nu, last, la, ld), 1n+Partial.triple(id)),
    Lifetime.sig_not(last, Partial.atom_def_vec(1n+last, Partial.nth_part_atom(last, la, id))),
    Lifetime.sig_const(last, False{}),
    Partial.nth_checked_atom_undef(nu, last, la, ld, id),
    Equal.trans(Lifetime.Sig(last),
      Lifetime.sig_not(last, Partial.atom_def_vec(1n+last, Partial.nth_part_atom(last, la, id))),
      Lifetime.sig_not(last, Lifetime.sig_const(last, True{})),
      Lifetime.sig_const(last, False{}),
      Equal.cong(Lifetime.Sig(last), Lifetime.Sig(last), s => Lifetime.sig_not(last, s),
        Partial.atom_def_vec(1n+last, Partial.nth_part_atom(last, la, id)),
        Lifetime.sig_const(last, True{}), Partial.atom_def_of_total(last, atbl, id)),
      NormLower.vec_not_const_true(1n+last)))
  +hatom = Equal.trans(Bool,
    FiniteEval.eval_core_machine(nc, nu, last, cctx, env,
      Formula.CAtom{Formula.AInTable{1n+Partial.triple(id)}}, t),
    Lifetime.sig_at(last, lp,
      Formula.nth_sig(last, Partial.build_checked_atoms(nu, last, la, ld), 1n+Partial.triple(id)), t),
    False{},
    FiniteEval.eval_core_atom(nc, nu, last, cctx, env, Formula.AInTable{1n+Partial.triple(id)}, t),
    Equal.trans(Bool,
      Lifetime.sig_at(last, lp,
        Formula.nth_sig(last, Partial.build_checked_atoms(nu, last, la, ld), 1n+Partial.triple(id)), t),
      Lifetime.sig_at(last, lp, Lifetime.sig_const(last, False{}), t), False{},
      Equal.cong(Lifetime.Sig(last), Bool, s => Lifetime.sig_at(last, lp, s, t),
        Formula.nth_sig(last, Partial.build_checked_atoms(nu, last, la, ld), 1n+Partial.triple(id)),
        Lifetime.sig_const(last, False{}), hsig),
      Lifetime.sig_at_const(last, lp, False{}, t)))
  Equal.trans(Bool,
    FiniteEval.eval_core_machine(nc, nu, last, cctx, env,
      Formula.CNot{Formula.CAtom{Formula.AInTable{1n+Partial.triple(id)}}}, t),
    Bool.not(FiniteEval.eval_core_machine(nc, nu, last, cctx, env,
      Formula.CAtom{Formula.AInTable{1n+Partial.triple(id)}}, t)), True{},
    FiniteEval.eval_core_not(nc, nu, last, cctx, env,
      Formula.CAtom{Formula.AInTable{1n+Partial.triple(id)}}, t),
    Equal.cong(Bool, Bool, Bool.not,
      FiniteEval.eval_core_machine(nc, nu, last, cctx, env,
        Formula.CAtom{Formula.AInTable{1n+Partial.triple(id)}}, t), False{}, hatom))

# [proof->req~behavioral-qualification~1]
def domain_core_ptruth_of_total(+nc: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<nc, nu, last>, +env: Environment.ListEnv<nu>, +t: Nat) ->
    {FiniteEval.eval_core_machine(nc, nu, last,
       Partial.checked_ctx(nc, nu, last, Partial.of_total_ctx(nc, nu, last, ctx)),
       env, Partial.domain_core(Partial.PTruth{}), t) == True{} : Bool}:
  FiniteEval.eval_core_truth(nc, nu, last,
    Partial.checked_ctx(nc, nu, last, Partial.of_total_ctx(nc, nu, last, ctx)), env, t)

# [proof->req~behavioral-qualification~1]
def program_check_total_domain_never_undefined(+nc: Nat, +nu: Nat, +last: Nat,
    +pctx: Partial.PartCtx<nc, nu, last>, +val: Formula.CoreFormula,
    +env: Environment.ListEnv<nu>, +t: Nat) ->
    {prog_verdict_eq(
       program_check(nc, nu, last, pctx, Prog{Formula.CTruth{}, val}, env, t),
       ProgUndefined{}) == False{} : Bool}:
  +cctx = Partial.checked_ctx(nc, nu, last, pctx)
  Equal.trans(Bool,
    prog_verdict_eq(program_check(nc, nu, last, pctx, Prog{Formula.CTruth{}, val}, env, t), ProgUndefined{}),
    Bool.not(FiniteEval.eval_core_machine(nc, nu, last, cctx, env, Formula.CTruth{}, t)), False{},
    program_check_undefined_eq(nc, nu, last, pctx, Prog{Formula.CTruth{}, val}, env, t),
    Equal.cong(Bool, Bool, Bool.not,
      FiniteEval.eval_core_machine(nc, nu, last, cctx, env, Formula.CTruth{}, t), True{},
      FiniteEval.eval_core_truth(nc, nu, last, cctx, env, t)))

# [proof->req~behavioral-qualification~1]
def program_check_total_domain_satisfied_eq(+nc: Nat, +nu: Nat, +last: Nat,
    +pctx: Partial.PartCtx<nc, nu, last>, +val: Formula.CoreFormula,
    +env: Environment.ListEnv<nu>, +t: Nat) ->
    {prog_verdict_eq(
       program_check(nc, nu, last, pctx, Prog{Formula.CTruth{}, val}, env, t),
       ProgSatisfied{}) ==
     FiniteEval.eval_core_machine(nc, nu, last,
       Partial.checked_ctx(nc, nu, last, pctx), env, val, t) : Bool}:
  +cctx = Partial.checked_ctx(nc, nu, last, pctx)
  +ev = FiniteEval.eval_core_machine(nc, nu, last, cctx, env, val, t)
  Equal.trans(Bool,
    prog_verdict_eq(program_check(nc, nu, last, pctx, Prog{Formula.CTruth{}, val}, env, t), ProgSatisfied{}),
    Bool.and(FiniteEval.eval_core_machine(nc, nu, last, cctx, env, Formula.CTruth{}, t), ev), ev,
    program_check_satisfied_eq(nc, nu, last, pctx, Prog{Formula.CTruth{}, val}, env, t),
    Equal.cong(Bool, Bool, d => Bool.and(d, ev),
      FiniteEval.eval_core_machine(nc, nu, last, cctx, env, Formula.CTruth{}, t), True{},
      FiniteEval.eval_core_truth(nc, nu, last, cctx, env, t)))

# Law 19: strict 3-verdict characterization of program_check + total embedding definedness.
# [proof->req~behavioral-qualification~1]
# [proof->req~behavioral-past-verification~1]
def checked_obs_and_program_agrees(+nc: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<nc, nu, last>,
    +pctx: Partial.PartCtx<nc, nu, last>, +prog: FormulaProgram,
    +val: Formula.CoreFormula, +env: Environment.ListEnv<nu>, +id: Nat, +t: Nat) ->
    Logic.And(
      {prog_verdict_eq(program_check(nc, nu, last, pctx, prog, env, t), ProgUndefined{}) ==
       Bool.not(FiniteEval.eval_core_machine(nc, nu, last,
         Partial.checked_ctx(nc, nu, last, pctx), env, prog_domain(prog), t)) : Bool},
      Logic.And(
        {prog_verdict_eq(program_check(nc, nu, last, pctx, prog, env, t), ProgSatisfied{}) ==
         Bool.and(
           FiniteEval.eval_core_machine(nc, nu, last,
             Partial.checked_ctx(nc, nu, last, pctx), env, prog_domain(prog), t),
           FiniteEval.eval_core_machine(nc, nu, last,
             Partial.checked_ctx(nc, nu, last, pctx), env, prog_value(prog), t)) : Bool},
        Logic.And(
          {prog_verdict_eq(program_check(nc, nu, last, pctx, prog, env, t), ProgViolated{}) ==
           Bool.and(
             FiniteEval.eval_core_machine(nc, nu, last,
               Partial.checked_ctx(nc, nu, last, pctx), env, prog_domain(prog), t),
             Bool.not(FiniteEval.eval_core_machine(nc, nu, last,
               Partial.checked_ctx(nc, nu, last, pctx), env, prog_value(prog), t))) : Bool},
          Logic.And(
            {FiniteEval.eval_core_machine(nc, nu, last,
               Partial.checked_ctx(nc, nu, last, Partial.of_total_ctx(nc, nu, last, ctx)),
               env, Partial.domain_core(Partial.PAtom{id}), t) == True{} : Bool},
            Logic.And(
              {FiniteEval.eval_core_machine(nc, nu, last,
                 Partial.checked_ctx(nc, nu, last, Partial.of_total_ctx(nc, nu, last, ctx)),
                 env, Partial.domain_core(Partial.PTruth{}), t) == True{} : Bool},
              {prog_verdict_eq(
                 program_check(nc, nu, last, pctx, Prog{Formula.CTruth{}, val}, env, t),
                 ProgUndefined{}) == False{} : Bool}))))):
  (program_check_undefined_eq(nc, nu, last, pctx, prog, env, t),
    (program_check_satisfied_eq(nc, nu, last, pctx, prog, env, t),
      (program_check_violated_eq(nc, nu, last, pctx, prog, env, t),
        (domain_core_patom_of_total(nc, nu, last, ctx, env, id, t),
          (domain_core_ptruth_of_total(nc, nu, last, ctx, env, t),
            program_check_total_domain_never_undefined(nc, nu, last, pctx, val, env, t))))))

# ---------------------------------------------------------------------------
# Section 4: Law 20 (body_check_and_common_check_correct)
# ---------------------------------------------------------------------------

def bool_and_assoc(+a: Bool, +b: Bool, +c: Bool) ->
    {Bool.and(Bool.and(a, b), c) == Bool.and(a, Bool.and(b, c)) : Bool}:
  match a:
    case False{}: {==}
    case True{}: {==}

# [proof->req~behavioral-qualification~1]
def constraint_check_root_sound(+nc: Nat, +nu: Nat, +last: Nat,
    +pctx: Partial.PartCtx<nc, nu, last>, +prog: FormulaProgram, +t: Nat,
    +hc: {constraint_check(nc, nu, last, pctx, FCRoot{prog}) == True{} : Bool},
    +hl: {Lifetime.sig_at(last, Trace.trace_loop(nc, nu, last, Partial.part_trace(nc, nu, last, pctx)),
            Formula.live_sig_of(nc, nu, last, Partial.part_trace(nc, nu, last, pctx),
              Trace.ids_root(nc, nu, Trace.trace_ids(nc, nu, last, Partial.part_trace(nc, nu, last, pctx)))),
            t) == True{} : Bool}) ->
    {program_check(nc, nu, last, pctx, prog,
       Environment.closed_list_env(nu,
         Trace.ids_root(nc, nu, Trace.trace_ids(nc, nu, last, Partial.part_trace(nc, nu, last, pctx)))),
       t) == ProgSatisfied{} : ProgVerdict}:
  +ctx = Partial.checked_ctx(nc, nu, last, pctx)
  +root = Trace.ids_root(nc, nu, Trace.trace_ids(nc, nu, last, Partial.part_trace(nc, nu, last, pctx)))
  +hd = FiniteEval.attached_for_obj_sound(nc, nu, last, ctx, root, prog_domain(prog), t,
    Logic.and_left(
      FiniteEval.attached_for_obj(nc, nu, last, ctx, root, prog_domain(prog)),
      FiniteEval.attached_for_obj(nc, nu, last, ctx, root, prog_value(prog)), hc), hl)
  +hv = FiniteEval.attached_for_obj_sound(nc, nu, last, ctx, root, prog_value(prog), t,
    Logic.and_right(
      FiniteEval.attached_for_obj(nc, nu, last, ctx, root, prog_domain(prog)),
      FiniteEval.attached_for_obj(nc, nu, last, ctx, root, prog_value(prog)), hc), hl)
  program_check_satisfied_complete(nc, nu, last, pctx, prog,
    Environment.closed_list_env(nu, root), t, hd, hv)

# [proof->req~behavioral-qualification~1]
def constraint_check_nested_sound(+nc: Nat, +nu: Nat, +last: Nat,
    +pctx: Partial.PartCtx<nc, nu, last>, +decl: FinLib.At(nc), +prog: FormulaProgram,
    +u: FinLib.At(nu), +t: Nat,
    +hc: {constraint_check(nc, nu, last, pctx, FCNested{decl, prog}) == True{} : Bool},
    +hhd: {FinLib.get(Bool, nu, FinLib.get(FinLib.Vec(Bool, nu), nc,
             Trace.ids_head(nc, nu, Trace.trace_ids(nc, nu, last, Partial.part_trace(nc, nu, last, pctx))),
             decl), u) == True{} : Bool},
    +hl: {Lifetime.sig_at(last, Trace.trace_loop(nc, nu, last, Partial.part_trace(nc, nu, last, pctx)),
            Formula.live_sig_of(nc, nu, last, Partial.part_trace(nc, nu, last, pctx), u),
            t) == True{} : Bool}) ->
    {program_check(nc, nu, last, pctx, prog,
       Environment.closed_list_env(nu, u), t) == ProgSatisfied{} : ProgVerdict}:
  +ctx = Partial.checked_ctx(nc, nu, last, pctx)
  +hd = FiniteEval.attached_finite_sound(nc, nu, last, ctx, decl, prog_domain(prog), u, t,
    Logic.and_left(
      FiniteEval.attached_finite(nc, nu, last, ctx, decl, prog_domain(prog)),
      FiniteEval.attached_finite(nc, nu, last, ctx, decl, prog_value(prog)), hc), hhd, hl)
  +hv = FiniteEval.attached_finite_sound(nc, nu, last, ctx, decl, prog_value(prog), u, t,
    Logic.and_right(
      FiniteEval.attached_finite(nc, nu, last, ctx, decl, prog_domain(prog)),
      FiniteEval.attached_finite(nc, nu, last, ctx, decl, prog_value(prog)), hc), hhd, hl)
  program_check_satisfied_complete(nc, nu, last, pctx, prog,
    Environment.closed_list_env(nu, u), t, hd, hv)

# [proof->req~behavioral-qualification~1]
def body_check_append(+nc: Nat, +nu: Nat, +last: Nat,
    +pctx: Partial.PartCtx<nc, nu, last>,
    +xs: List<&2, FiniteConstraint<nc>>, +ys: List<&2, FiniteConstraint<nc>>) ->
    {body_check(nc, nu, last, pctx, FiniteEval.list_append(FiniteConstraint<nc>, xs, ys)) ==
     Bool.and(body_check(nc, nu, last, pctx, xs), body_check(nc, nu, last, pctx, ys)) : Bool}:
  match xs:
    case Nil{}: {==}
    case c <> t:
      Equal.trans(Bool,
        Bool.and(constraint_check(nc, nu, last, pctx, c),
          body_check(nc, nu, last, pctx, FiniteEval.list_append(FiniteConstraint<nc>, t, ys))),
        Bool.and(constraint_check(nc, nu, last, pctx, c),
          Bool.and(body_check(nc, nu, last, pctx, t), body_check(nc, nu, last, pctx, ys))),
        Bool.and(
          Bool.and(constraint_check(nc, nu, last, pctx, c), body_check(nc, nu, last, pctx, t)),
          body_check(nc, nu, last, pctx, ys)),
        Equal.cong(Bool, Bool, b => Bool.and(constraint_check(nc, nu, last, pctx, c), b),
          body_check(nc, nu, last, pctx, FiniteEval.list_append(FiniteConstraint<nc>, t, ys)),
          Bool.and(body_check(nc, nu, last, pctx, t), body_check(nc, nu, last, pctx, ys)),
          body_check_append(nc, nu, last, pctx, t, ys)),
        Equal.sym(Bool,
          Bool.and(
            Bool.and(constraint_check(nc, nu, last, pctx, c), body_check(nc, nu, last, pctx, t)),
            body_check(nc, nu, last, pctx, ys)),
          Bool.and(constraint_check(nc, nu, last, pctx, c),
            Bool.and(body_check(nc, nu, last, pctx, t), body_check(nc, nu, last, pctx, ys))),
          bool_and_assoc(constraint_check(nc, nu, last, pctx, c),
            body_check(nc, nu, last, pctx, t), body_check(nc, nu, last, pctx, ys))))

# [proof->req~behavioral-qualification~1]
def common_check_sound(+nc: Nat, +nu: Nat, +last: Nat,
    +m: FiniteModel<nc>, +pctx: Partial.PartCtx<nc, nu, last>,
    +h: {common_check(nc, nu, last, m, pctx) == True{} : Bool}) ->
    Logic.And(
      {Lasso.lasso_checks(nc, nu, last, model_core(nc, m), Partial.part_trace(nc, nu, last, pctx)) == True{} : Bool},
      {body_check(nc, nu, last, pctx, model_constraints(nc, m)) == True{} : Bool}):
  (Logic.and_left(
     Lasso.lasso_checks(nc, nu, last, model_core(nc, m), Partial.part_trace(nc, nu, last, pctx)),
     body_check(nc, nu, last, pctx, model_constraints(nc, m)), h),
   Logic.and_right(
     Lasso.lasso_checks(nc, nu, last, model_core(nc, m), Partial.part_trace(nc, nu, last, pctx)),
     body_check(nc, nu, last, pctx, model_constraints(nc, m)), h))

# [proof->req~behavioral-qualification~1]
def common_check_complete(+nc: Nat, +nu: Nat, +last: Nat,
    +m: FiniteModel<nc>, +pctx: Partial.PartCtx<nc, nu, last>,
    +hs: {Lasso.lasso_checks(nc, nu, last, model_core(nc, m), Partial.part_trace(nc, nu, last, pctx)) == True{} : Bool},
    +hb: {body_check(nc, nu, last, pctx, model_constraints(nc, m)) == True{} : Bool}) ->
    {common_check(nc, nu, last, m, pctx) == True{} : Bool}:
  Logic.and_join(
    Lasso.lasso_checks(nc, nu, last, model_core(nc, m), Partial.part_trace(nc, nu, last, pctx)),
    body_check(nc, nu, last, pctx, model_constraints(nc, m)), hs, hb)

# [proof->req~behavioral-qualification~1]
def transitions_program_agrees(+nc: Nat, +nu: Nat, +last: Nat,
    +pctx: Partial.PartCtx<nc, nu, last>,
    +ctx_f: Formula.SourceFormula, +ch: Transitions.Chain,
    +env: Environment.ListEnv<nu>, +t: Nat) ->
    {prog_verdict_eq(
       program_check(nc, nu, last, pctx,
         Prog{Formula.CTruth{}, NormLower.lower(Transitions.chain_expand(ctx_f, ch))}, env, t),
       ProgSatisfied{}) ==
     FiniteEval.eval_core_machine(nc, nu, last,
       Partial.checked_ctx(nc, nu, last, pctx), env,
       NormLower.lower(Transitions.chain_expand(ctx_f, ch)), t) : Bool}:
  program_check_total_domain_satisfied_eq(nc, nu, last, pctx,
    NormLower.lower(Transitions.chain_expand(ctx_f, ch)), env, t)

# [proof->req~behavioral-qualification~1]
def patterns_program_agrees(+nc: Nat, +nu: Nat, +last: Nat,
    +pctx: Partial.PartCtx<nc, nu, last>,
    +pat: Patterns.PatKind, +sc: Patterns.Scope,
    +env: Environment.ListEnv<nu>, +t: Nat) ->
    {prog_verdict_eq(
       program_check(nc, nu, last, pctx,
         Prog{Formula.CTruth{}, NormLower.lower(Patterns.pattern_expand(pat, sc))}, env, t),
       ProgSatisfied{}) ==
     FiniteEval.eval_core_machine(nc, nu, last,
       Partial.checked_ctx(nc, nu, last, pctx), env,
       NormLower.lower(Patterns.pattern_expand(pat, sc)), t) : Bool}:
  program_check_total_domain_satisfied_eq(nc, nu, last, pctx,
    NormLower.lower(Patterns.pattern_expand(pat, sc)), env, t)

# Law 20: common_check decomposition, body_check append homomorphism, and Transitions/Patterns lowering agreement.
# [proof->req~behavioral-qualification~1]
def body_check_and_common_check_correct(+nc: Nat, +nu: Nat, +last: Nat,
    +m: FiniteModel<nc>, +pctx: Partial.PartCtx<nc, nu, last>,
    +xs: List<&2, FiniteConstraint<nc>>, +ys: List<&2, FiniteConstraint<nc>>,
    +ctx_f: Formula.SourceFormula, +ch: Transitions.Chain,
    +pat: Patterns.PatKind, +sc: Patterns.Scope,
    +env: Environment.ListEnv<nu>, +t: Nat) ->
    Logic.And(
      {common_check(nc, nu, last, m, pctx) ==
       Bool.and(
         Lasso.lasso_checks(nc, nu, last, model_core(nc, m), Partial.part_trace(nc, nu, last, pctx)),
         body_check(nc, nu, last, pctx, model_constraints(nc, m))) : Bool},
      Logic.And(
        {body_check(nc, nu, last, pctx, FiniteEval.list_append(FiniteConstraint<nc>, xs, ys)) ==
         Bool.and(body_check(nc, nu, last, pctx, xs), body_check(nc, nu, last, pctx, ys)) : Bool},
        Logic.And(
          {prog_verdict_eq(
             program_check(nc, nu, last, pctx,
               Prog{Formula.CTruth{}, NormLower.lower(Transitions.chain_expand(ctx_f, ch))}, env, t),
             ProgSatisfied{}) ==
           FiniteEval.eval_core_machine(nc, nu, last,
             Partial.checked_ctx(nc, nu, last, pctx), env,
             NormLower.lower(Transitions.chain_expand(ctx_f, ch)), t) : Bool},
          {prog_verdict_eq(
             program_check(nc, nu, last, pctx,
               Prog{Formula.CTruth{}, NormLower.lower(Patterns.pattern_expand(pat, sc))}, env, t),
             ProgSatisfied{}) ==
           FiniteEval.eval_core_machine(nc, nu, last,
             Partial.checked_ctx(nc, nu, last, pctx), env,
             NormLower.lower(Patterns.pattern_expand(pat, sc)), t) : Bool}))):
  ({==},
    (body_check_append(nc, nu, last, pctx, xs, ys),
      (transitions_program_agrees(nc, nu, last, pctx, ctx_f, ch, env, t),
        patterns_program_agrees(nc, nu, last, pctx, pat, sc, env, t))))

# ---------------------------------------------------------------------------
# Section 5: Kernel-checked smoke tests (strict program_check vs truth-only mutant)
# ---------------------------------------------------------------------------

def smoke_ids() -> Trace.Identities<1n, 1n>:
  Trace.Identities{
    FinLib.ZeroIndex{},
    FinLib.Cell{FinLib.Cell{False{}, FinLib.VNil{}}, FinLib.VNil{}},
    FinLib.Cell{None{}, FinLib.VNil{}}
  }

def smoke_deref_slot() -> FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 1n), 1n), 1n):
  FinLib.Cell{FinLib.Cell{FinLib.Cell{False{}, FinLib.VNil{}}, FinLib.VNil{}}, FinLib.VNil{}}

def smoke_tr_single() -> Trace.LassoTrace<1n, 1n, 0n>:
  Trace.LassoTrace{
    smoke_ids(),
    FinLib.ZeroIndex{},
    FinLib.Cell{FinLib.Cell{True{}, FinLib.VNil{}}, FinLib.VNil{}},
    FinLib.Cell{smoke_deref_slot(), FinLib.VNil{}}
  }

def smoke_pctx_missing0() -> Partial.PartCtx<1n, 1n, 0n>:
  Partial.PartCtx{
    smoke_tr_single(),
    FinLib.Cell{None{}, FinLib.VNil{}} <> Nil{},
    Nil{}
  }

def smoke_tr_two() -> Trace.LassoTrace<1n, 1n, 1n>:
  Trace.LassoTrace{
    smoke_ids(),
    FinLib.NextIndex{FinLib.ZeroIndex{}},
    FinLib.Cell{FinLib.Cell{True{}, FinLib.VNil{}},
      FinLib.Cell{FinLib.Cell{True{}, FinLib.VNil{}}, FinLib.VNil{}}},
    FinLib.Cell{smoke_deref_slot(), FinLib.Cell{smoke_deref_slot(), FinLib.VNil{}}}
  }

def smoke_pctx_missing_at_zero() -> Partial.PartCtx<1n, 1n, 1n>:
  Partial.PartCtx{
    smoke_tr_two(),
    FinLib.Cell{None{}, FinLib.Cell{Some{True{}}, FinLib.VNil{}}} <> Nil{},
    Nil{}
  }

def smoke_env_root() -> Environment.ListEnv<1n>:
  Environment.closed_list_env(1n, FinLib.ZeroIndex{})

def smoke_prog_implies() -> FormulaProgram:
  program_of_pformula(Partial.PImplies{Partial.PNot{Partial.PTruth{}}, Partial.PAtom{0n}})

def smoke_prog_once() -> FormulaProgram:
  program_of_pformula(Partial.POnce{Partial.PAtom{0n}})

# Strict checker rejects vacuously-true implication over missing atom 0 as ProgUndefined.
# [utest->req~behavioral-qualification~1]
def smoke_missing_implies_strict() ->
    {program_check(1n, 1n, 0n, smoke_pctx_missing0(), smoke_prog_implies(), smoke_env_root(), 0n) ==
     ProgUndefined{} : ProgVerdict}:
  {==}

# Truth-only mutant wrongly accepts the same missing-atom implication as ProgSatisfied.
# [utest->req~behavioral-qualification~1]
def smoke_missing_implies_mutant() ->
    {program_check_truth_only(1n, 1n, 0n, smoke_pctx_missing0(), smoke_prog_implies(), smoke_env_root(), 0n) ==
     ProgSatisfied{} : ProgVerdict}:
  {==}

# Strict checker catches missing atom 0 at t=0 via history registers when checking POnce at t=2.
# [utest->req~behavioral-qualification~1]
# [utest->req~behavioral-past-verification~1]
def smoke_missing_at_zero_once_strict() ->
    {program_check(1n, 1n, 1n, smoke_pctx_missing_at_zero(), smoke_prog_once(), smoke_env_root(), 2n) ==
     ProgUndefined{} : ProgVerdict}:
  {==}

# Truth-only mutant wrongly accepts POnce at t=2 because atom 0 is Some{True} at loop slot 1.
# [utest->req~behavioral-qualification~1]
# [utest->req~behavioral-past-verification~1]
def smoke_missing_at_zero_once_mutant() ->
    {program_check_truth_only(1n, 1n, 1n, smoke_pctx_missing_at_zero(), smoke_prog_once(), smoke_env_root(), 2n) ==
     ProgSatisfied{} : ProgVerdict}:
  {==}
