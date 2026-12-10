import Base
import ../constraint_integer/Fragment.bend as Fragment
import ../constraint_typing/Constraint.bend as Constraint
import ../constraint_typing/Expr.bend as Expr
import ../constraint_typing/Scope.bend as Scope
import ../syntax/Context.bend as Context
import ../../FormalCD/structure/Name.bend as Name

# Single-site external-domain mutation candidate for #387 (SoSyM Appendix 4 D.4):
# Defines a concrete externally bound constraint on `Fragment.support()` with one
# external binder `ext : comp` (BinderId 10) and body `False`.
# When the toggle selects the empty domain, the external binder's domain is
# `comp \ comp` (empty on the Appendix 6 model), so the derived predicate holds
# vacuously. When mutated to select the live domain, the external binder's domain
# becomes `comp` (live `{ecu_obj, display_obj}`), so the derived predicate fails
# at `display_obj`. Under both toggle values, the external domain chain remains
# well-typed (`selected_domains` inhabits
# `Constraint.Domains<Fragment.support(), ext_ctx()>`), isolating external-domain
# vacuity from domain-chain well-typedness.
def use_empty_external_domain() -> Bool:
  True{}

def ext_binder() -> Scope.Local<Fragment.support()>:
  Scope.Local{Context.BinderId{10n}, Name.Name{"ext", {==}}, Fragment.v_comp()}

def ext_ctx() -> List<&2, Scope.Local<Fragment.support()>>:
  [ext_binder()]

def ext_body() -> Expr.Expr<Fragment.support(), ext_ctx(), Scope.BooleanTy{}>:
  Expr.boolean_expr(Fragment.support(), ext_ctx(), False{})

# [impl->req~clafer-constraint-predicates~1]
def ext_constraint() -> Constraint.Constraint:
  Constraint.Constraint{Fragment.support(), ext_ctx(), ext_body()}

def empty_domain() ->
    Expr.Expr<Fragment.support(), [], Scope.CollectionTy{Scope.Objects{Fragment.v_comp()}}>:
  Expr.set_op_expr(
    Fragment.support(),
    [],
    Expr.DifferenceOp{},
    Scope.Objects{Fragment.v_comp()},
    Expr.extent_expr(Fragment.support(), [], Fragment.v_comp()),
    Expr.extent_expr(Fragment.support(), [], Fragment.v_comp()))

def live_domain() ->
    Expr.Expr<Fragment.support(), [], Scope.CollectionTy{Scope.Objects{Fragment.v_comp()}}>:
  Expr.extent_expr(Fragment.support(), [], Fragment.v_comp())

# [impl->req~clafer-constraint-predicates~1]
def domain_at(use_empty: Bool) ->
    Expr.Expr<Fragment.support(), [], Scope.CollectionTy{Scope.Objects{Fragment.v_comp()}}>:
  match use_empty:
    case True{}: empty_domain()
    case False{}: live_domain()

# [impl->req~clafer-constraint-predicates~1]
def domains_at(+use_empty: Bool) -> Constraint.Domains<Fragment.support(), ext_ctx()>:
  Constraint.domains_cons(
    Fragment.support(),
    ext_binder(),
    [],
    Constraint.domains_nil(Fragment.support()),
    {==},
    domain_at(use_empty))

def selected_domain() ->
    Expr.Expr<Fragment.support(), [], Scope.CollectionTy{Scope.Objects{Fragment.v_comp()}}>:
  domain_at(use_empty_external_domain())

# [impl->req~clafer-constraint-predicates~1]
def selected_domains() -> Constraint.Domains<Fragment.support(), ext_ctx()>:
  domains_at(use_empty_external_domain())

def bool_to_nat(b: Bool) -> Nat:
  match b:
    case True{}: 1n
    case False{}: 0n

def selected_predicate_verdict() -> Nat:
  bool_to_nat(use_empty_external_domain())
