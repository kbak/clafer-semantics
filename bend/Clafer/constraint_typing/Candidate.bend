import Base
import ./Scope.bend as Scope
import ./Constraint.bend as Constraint
import ./Source.bend as Source

# Single mutation site: when set to False{}, the inner equality RHS in
# nested_constraint() resolves to the inner shadowed binder "x" (BinderId 11,
# de Bruijn position 0) instead of the outer binder "x" (BinderId 10, position 1).
# Both binders share sort Objects(v3), so expression typing and boundary input
# validation remain satisfied in the mutant, isolating lexical variable binding.
def preserve_outer_binder() -> Bool:
  True{}

def rhs_var_at(keep: Bool) -> Scope.Var<Source.support(),Source.nested_ctx(),Source.v3()>:
  match keep:
    case True{}: Source.outer_var()
    case False{}: Source.inner_var()

def rhs_var() -> Scope.Var<Source.support(),Source.nested_ctx(),Source.v3()>:
  rhs_var_at(preserve_outer_binder())

def constraint_at(keep: Bool) -> Constraint.Constraint:
  Constraint.Constraint{Source.support(),[],Source.nested_with_rhs(rhs_var_at(keep))}

def constraint() -> Constraint.Constraint:
  constraint_at(preserve_outer_binder())
