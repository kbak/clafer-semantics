import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Nat.bend as NatLib
import ../../Core/Syntax.bend as Syntax

# Resolved initializer classification, explicit clock selection, diagnostics,
# and obligation elaboration for behavioral Clafer
# (SoSyM Appendix 3 defaulting, behavioral §5 Definitions 3–5 / §6.1,
# accepted #170/#194 decisions).
# Canonical Lean references:
#   Clafer/Behavioral/{InitializerClassification,Initializers,InitializerClockSelection}.lean.

# ---------------------------------------------------------------------------
# 1. Pure-Data types (clocks, selections, diagnostics, metadata, obligations)
# ---------------------------------------------------------------------------

# Classified timing for `:=` initializers (Clafer.Behavioral.Initializers.Classification.Clock).
# [impl->req~behavioral-initializer-contract~1]
type Clock is Data:
  CInstBirth{}
  CParBirth{}
  CGlobZero{}

# Authored explicit clock choice, independent of multiplicity (#194).
# [impl->req~initializer-clock-selection~1]
type ClockChoice is Data:
  SelInst{}
  SelColl{}

# Unsupported-form and range diagnostics (Classification.Diagnostic).
# [impl->req~behavioral-initializer-contract~1]
# [impl->req~initializer-clock-selection~1]
type Diagnostic is Data:
  DInvalidMult{}
  DParentlessMult{}
  DScalarNotEst{}

# Resolved declaration metadata retaining authored omission vs explicit range.
# [impl->req~behavioral-initializer-contract~1]
type DeclMeta is Data:
  DeclMeta{
    +is_abs: Bool,
    +parented: Bool,
    +authored: Maybe<&2, NatLib.Range>,
    +parent_group: Syntax.GroupCard
  }

# Source equation form: `=` (constant every-live) vs `:=` (initial).
# [impl->req~behavioral-initializer-contract~1]
type InitForm is Data:
  FormConst{}
  FormInit{}

# Elaborated obligation clock (Initializers.Clock).
# [impl->req~behavioral-initializer-contract~1]
# [impl->req~initializer-clock-selection~1]
type InitClock is Data:
  ICEveryLive{}
  ICInstanceBirth{}
  ICParentBirth{}
  ICGlobalZero{}

# Original declaration context origin (Transport.Origin).
# [impl->req~behavioral-initializer-contract~1]
type OriginKind is Data:
  OKRoot{}
  OKParent{}

# Resolved initializer obligation retaining original declaration, origin, clock, and RHS ID.
# [impl->req~behavioral-initializer-contract~1]
type Obligation is Data:
  Oblig{
    +decl_id: Nat,
    +origin: OriginKind,
    +clock: InitClock,
    +rhs_id: Nat
  }

# Data-first classification/elaboration outcome (avoids reserved Base.Result).
# [impl->req~behavioral-initializer-contract~1]
# [impl->req~initializer-clock-selection~1]
type ClassOutcome<-A: Data> is Data:
  COk{+val: A}
  CErr{+err: Diagnostic}

# ---------------------------------------------------------------------------
# 2. Accessors, decidable equalities, and clock helpers
# ---------------------------------------------------------------------------

def clock_eq(+a: Clock, +b: Clock) -> Bool:
  match a b:
    case CInstBirth{} CInstBirth{}: True{}
    case CParBirth{} CParBirth{}: True{}
    case CGlobZero{} CGlobZero{}: True{}
    case _ _: False{}

def clock_is_inst(+c: Clock) -> Bool:
  match c:
    case CInstBirth{}: True{}
    case CParBirth{}: False{}
    case CGlobZero{}: False{}

def clock_choice_eq(+a: ClockChoice, +b: ClockChoice) -> Bool:
  match a b:
    case SelInst{} SelInst{}: True{}
    case SelColl{} SelColl{}: True{}
    case _ _: False{}

# Collection clock determined solely by original declaration parentedness.
# [impl->req~initializer-clock-selection~1]
def collection_clock(+parented: Bool) -> Clock:
  match parented:
    case True{}: CParBirth{}
    case False{}: CGlobZero{}

# Resolves an explicit authored clock choice (Classification.Selection.resolve).
# [impl->req~initializer-clock-selection~1]
def resolve_choice(+ch: ClockChoice, +parented: Bool) -> Clock:
  match ch:
    case SelInst{}: CInstBirth{}
    case SelColl{}: collection_clock(parented)

def diag_eq(+a: Diagnostic, +b: Diagnostic) -> Bool:
  match a b:
    case DInvalidMult{} DInvalidMult{}: True{}
    case DParentlessMult{} DParentlessMult{}: True{}
    case DScalarNotEst{} DScalarNotEst{}: True{}
    case _ _: False{}

def meta_is_abs(m: DeclMeta) -> Bool:
  match m:
    case DeclMeta{ia, _, _, _}: ia

def meta_parented(m: DeclMeta) -> Bool:
  match m:
    case DeclMeta{_, par, _, _}: par

def meta_authored(m: DeclMeta) -> Maybe<&2, NatLib.Range>:
  match m:
    case DeclMeta{_, _, auth, _}: auth

def meta_parent_group(m: DeclMeta) -> Syntax.GroupCard:
  match m:
    case DeclMeta{_, _, _, pg}: pg

def init_form_eq(+a: InitForm, +b: InitForm) -> Bool:
  match a b:
    case FormConst{} FormConst{}: True{}
    case FormInit{} FormInit{}: True{}
    case _ _: False{}

def init_clock_of_clock(+c: Clock) -> InitClock:
  match c:
    case CInstBirth{}: ICInstanceBirth{}
    case CParBirth{}: ICParentBirth{}
    case CGlobZero{}: ICGlobalZero{}

def init_clock_eq(+a: InitClock, +b: InitClock) -> Bool:
  match a b:
    case ICEveryLive{} ICEveryLive{}: True{}
    case ICInstanceBirth{} ICInstanceBirth{}: True{}
    case ICParentBirth{} ICParentBirth{}: True{}
    case ICGlobalZero{} ICGlobalZero{}: True{}
    case _ _: False{}

def origin_of_parented(+parented: Bool) -> OriginKind:
  match parented:
    case True{}: OKParent{}
    case False{}: OKRoot{}

def origin_eq(+a: OriginKind, +b: OriginKind) -> Bool:
  match a b:
    case OKRoot{} OKRoot{}: True{}
    case OKParent{} OKParent{}: True{}
    case _ _: False{}

def oblig_decl(o: Obligation) -> Nat:
  match o:
    case Oblig{d, _, _, _}: d

def oblig_origin(o: Obligation) -> OriginKind:
  match o:
    case Oblig{_, org, _, _}: org

def oblig_clock(o: Obligation) -> InitClock:
  match o:
    case Oblig{_, _, clk, _}: clk

def oblig_rhs(o: Obligation) -> Nat:
  match o:
    case Oblig{_, _, _, r}: r

def oblig_eq(+a: Obligation, +b: Obligation) -> Bool:
  match a b:
    case Oblig{d1, o1, c1, r1} Oblig{d2, o2, c2, r2}:
      Bool.and(NatLib.nat_eq(d1, d2),
        Bool.and(origin_eq(o1, o2),
          Bool.and(init_clock_eq(c1, c2), NatLib.nat_eq(r1, r2))))

def outcome_clock_eq(+a: ClassOutcome<Clock>, +b: ClassOutcome<Clock>) -> Bool:
  match a b:
    case COk{x} COk{y}: clock_eq(x, y)
    case CErr{e1} CErr{e2}: diag_eq(e1, e2)
    case _ _: False{}

def outcome_oblig_eq(+a: ClassOutcome<Obligation>, +b: ClassOutcome<Obligation>) -> Bool:
  match a b:
    case COk{x} COk{y}: oblig_eq(x, y)
    case CErr{e1} CErr{e2}: diag_eq(e1, e2)
    case _ _: False{}

# ---------------------------------------------------------------------------
# 3. Range validity, plurality, effective authored range, classifier, elaboration
# ---------------------------------------------------------------------------

# Authored range validity: omitted range is valid; explicit range must satisfy lo <= hi.
# [impl->req~behavioral-initializer-contract~1]
# [impl->req~initializer-clock-selection~1]
def valid_range_opt(+mr: Maybe<&2, NatLib.Range>) -> Bool:
  match mr:
    case None{}: True{}
    case Some{r}: NatLib.valid_range_bool(r)

# Plurality test (Classification.plural): upper bound > 1 or unbounded.
# [impl->req~behavioral-initializer-contract~1]
def is_plural_range(+r: NatLib.Range) -> Bool:
  match r:
    case NatLib.Range{_, NatLib.Unbounded{}}: True{}
    case NatLib.Range{_, NatLib.Finite{u}}: NatLib.is_lt(1n, u)

# Effective range from authored metadata (omitted abstract -> unrestricted;
# omitted concrete -> parent group child default; explicit -> itself).
# [impl->req~behavioral-initializer-contract~1]
def effective_authored(+meta: DeclMeta) -> NatLib.Range:
  match meta:
    case DeclMeta{is_abs, _, authored, parent_group}:
      match is_abs authored:
        case _ Some{r}: r
        case True{} None{}: NatLib.unrestricted()
        case False{} None{}: Syntax.group_card_child_default(parent_group)

# Abstract per-instance scalar admission gate.
# [impl->req~behavioral-initializer-contract~1]
# [impl->req~initializer-clock-selection~1]
def apply_scalar_check(+is_abs: Bool, +scalar_rhs: Bool, +c: Clock) -> ClassOutcome<Clock>:
  match is_abs scalar_rhs c:
    case False{} _ _: COk{c}
    case True{} True{} _: COk{c}
    case True{} False{} CInstBirth{}: CErr{DScalarNotEst{}}
    case True{} False{} CParBirth{}: COk{CParBirth{}}
    case True{} False{} CGlobZero{}: COk{CGlobZero{}}

def clock_of_plural(+pl: Bool) -> ClassOutcome<Clock>:
  match pl:
    case True{}: COk{CParBirth{}}
    case False{}: COk{CInstBirth{}}

def clock_of_unrestricted(+is_unr: Bool) -> ClassOutcome<Clock>:
  match is_unr:
    case True{}: COk{CGlobZero{}}
    case False{}: CErr{DParentlessMult{}}

def classify_shorthand_parentless(+authored: Maybe<&2, NatLib.Range>) -> ClassOutcome<Clock>:
  match authored:
    case None{}: COk{CInstBirth{}}
    case Some{r}: clock_of_unrestricted(NatLib.range_eq(r, NatLib.unrestricted()))

def classify_shorthand_parented(+is_abs: Bool, +authored: Maybe<&2, NatLib.Range>,
    +parent_group: Syntax.GroupCard) -> ClassOutcome<Clock>:
  match is_abs authored:
    case True{} None{}: COk{CInstBirth{}}
    case False{} None{}:
      clock_of_plural(is_plural_range(Syntax.group_card_child_default(parent_group)))
    case _ Some{r}:
      clock_of_plural(is_plural_range(r))

def classify_shorthand(+is_abs: Bool, +parented: Bool,
    +authored: Maybe<&2, NatLib.Range>, +parent_group: Syntax.GroupCard) -> ClassOutcome<Clock>:
  match is_abs parented:
    case True{} False{}: classify_shorthand_parentless(authored)
    case True{} True{}: classify_shorthand_parented(True{}, authored, parent_group)
    case False{} False{}: classify_shorthand_parented(False{}, authored, parent_group)
    case False{} True{}: classify_shorthand_parented(False{}, authored, parent_group)

def classify_selected(+is_abs: Bool, +parented: Bool,
    +authored: Maybe<&2, NatLib.Range>, +parent_group: Syntax.GroupCard,
    +choice: Maybe<&2, ClockChoice>) -> ClassOutcome<Clock>:
  match choice:
    case Some{ch}: COk{resolve_choice(ch, parented)}
    case None{}: classify_shorthand(is_abs, parented, authored, parent_group)

def finish_classify(+is_abs: Bool, +scalar_rhs: Bool,
    +sel: ClassOutcome<Clock>) -> ClassOutcome<Clock>:
  match sel:
    case CErr{e}: CErr{e}
    case COk{c}: apply_scalar_check(is_abs, scalar_rhs, c)

def classify_valid(+valid: Bool, +is_abs: Bool, +parented: Bool,
    +authored: Maybe<&2, NatLib.Range>, +parent_group: Syntax.GroupCard,
    +scalar_rhs: Bool, +choice: Maybe<&2, ClockChoice>) -> ClassOutcome<Clock>:
  match valid:
    case False{}: CErr{DInvalidMult{}}
    case True{}:
      finish_classify(is_abs, scalar_rhs,
        classify_selected(is_abs, parented, authored, parent_group, choice))

# Independent resolved source classifier (Clafer.Behavioral.Initializers.Classification.classify).
# Validates authored range before clock selection; applies abstract per-instance scalar admission
# after clock resolution.
# [impl->req~behavioral-initializer-contract~1]
# [impl->req~initializer-clock-selection~1]
def classify(+meta: DeclMeta, +scalar_rhs: Bool,
    +choice: Maybe<&2, ClockChoice>) -> ClassOutcome<Clock>:
  match meta:
    case DeclMeta{is_abs, parented, authored, parent_group}:
      classify_valid(valid_range_opt(authored), is_abs, parented, authored,
        parent_group, scalar_rhs, choice)

def wrap_obligation(+decl_id: Nat, +origin: OriginKind, +rhs_id: Nat,
    +res: ClassOutcome<Clock>) -> ClassOutcome<Obligation>:
  match res:
    case CErr{e}: CErr{e}
    case COk{c}: COk{Oblig{decl_id, origin, init_clock_of_clock(c), rhs_id}}

# Elaborates `=` (every-live, ignoring clock selection) vs `:=` (classified clock).
# Matches Clafer.Behavioral.Initializers.elaborate.
# [impl->req~behavioral-initializer-contract~1]
# [impl->req~initializer-clock-selection~1]
def elaborate(+decl_id: Nat, +form: InitForm, +meta: DeclMeta,
    +scalar_rhs: Bool, +rhs_id: Nat, +choice: Maybe<&2, ClockChoice>) ->
    ClassOutcome<Obligation>:
  match form:
    case FormConst{}:
      COk{Oblig{decl_id, origin_of_parented(meta_parented(meta)), ICEveryLive{}, rhs_id}}
    case FormInit{}:
      wrap_obligation(decl_id, origin_of_parented(meta_parented(meta)), rhs_id,
        classify(meta, scalar_rhs, choice))

# Inherited obligation retains its original origin, clock, and RHS through refinement.
# Matches Clafer.Behavioral.Initializers.Classification.inherit.
# [impl->req~behavioral-initializer-contract~1]
def inherit_obligation(+o: Obligation, +refined: NatLib.Range) -> Obligation:
  o

# ---------------------------------------------------------------------------
# 4. Proved theorems (Laws 14–16 and supporting classification lemmas)
# ---------------------------------------------------------------------------

def plural_group_default_false(+g: Syntax.GroupCard) ->
    {is_plural_range(Syntax.group_card_child_default(g)) == False{} : Bool}:
  match g:
    case Syntax.GBounds{r}:
      match r:
        case NatLib.Range{lo, hi}:
          match lo hi:
            case 0n NatLib.Unbounded{}: {==}
            case 1n+_ NatLib.Unbounded{}: {==}
            case _ NatLib.Finite{_}: {==}
    case Syntax.GXor{}: {==}
    case Syntax.GOr{}: {==}
    case Syntax.GMux{}: {==}
    case Syntax.GOpt{}: {==}

# Law 14 (general scalar): ordinary concrete omitted-multiplicity child defaults to single.
# [proof->req~behavioral-initializer-contract~1]
def classification_ordinary_default_single_any_scalar(+g: Syntax.GroupCard, +scalar_rhs: Bool) ->
    {classify(DeclMeta{False{}, True{}, None{}, g}, scalar_rhs, None{}) ==
     COk{CInstBirth{}} : ClassOutcome<Clock>}:
  %Equal.sym(Bool, is_plural_range(Syntax.group_card_child_default(g)), False{},
     plural_group_default_false(g)) :
    {finish_classify(False{}, scalar_rhs, clock_of_plural(_)) ==
     COk{CInstBirth{}} : ClassOutcome<Clock>}
  {==}

# Law 14: matches Clafer.Behavioral.Initializers.Classification.ordinary_default_single.
# [proof->req~behavioral-initializer-contract~1]
def classification_ordinary_default_single(+g: Syntax.GroupCard) ->
    {classify(DeclMeta{False{}, True{}, None{}, g}, False{}, None{}) ==
     COk{CInstBirth{}} : ClassOutcome<Clock>}:
  classification_ordinary_default_single_any_scalar(g, False{})

# Matches Clafer.Behavioral.Initializers.ordinary_initial_supported.
# [proof->req~behavioral-initializer-contract~1]
def ordinary_initial_supported(+decl_id: Nat, +rhs_id: Nat, +g: Syntax.GroupCard) ->
    {elaborate(decl_id, FormInit{}, DeclMeta{False{}, True{}, None{}, g}, False{}, rhs_id, None{}) ==
     COk{Oblig{decl_id, OKParent{}, ICInstanceBirth{}, rhs_id}} : ClassOutcome<Obligation>}:
  %Equal.sym(ClassOutcome<Clock>,
     classify(DeclMeta{False{}, True{}, None{}, g}, False{}, None{}),
     COk{CInstBirth{}},
     classification_ordinary_default_single(g)) :
    {wrap_obligation(decl_id, OKParent{}, rhs_id, _) ==
     COk{Oblig{decl_id, OKParent{}, ICInstanceBirth{}, rhs_id}} : ClassOutcome<Obligation>}
  {==}

# Matches Clafer.Behavioral.Initializers.Classification.explicit_classification.
# [proof->req~initializer-clock-selection~1]
def explicit_classification(+meta: DeclMeta, +scalar_rhs: Bool, +ch: ClockChoice,
    hv: {valid_range_opt(meta_authored(meta)) == True{} : Bool}) ->
    {classify(meta, scalar_rhs, Some{ch}) ==
     apply_scalar_check(meta_is_abs(meta), scalar_rhs, resolve_choice(ch, meta_parented(meta))) :
     ClassOutcome<Clock>}:
  match meta:
    case DeclMeta{is_abs, parented, authored, parent_group}:
      %Equal.sym(Bool, valid_range_opt(authored), True{}, hv) :
        {classify_valid(_, is_abs, parented, authored, parent_group, scalar_rhs, Some{ch}) ==
         apply_scalar_check(is_abs, scalar_rhs, resolve_choice(ch, parented)) : ClassOutcome<Clock>}
      {==}

# Law 15: altering a valid multiplicity never alters an explicitly selected clock
# or its abstract scalar diagnostic. Matches Classification.explicit_bound_independent.
# [proof->req~initializer-clock-selection~1]
def classification_explicit_bound_independent(
    +is_abs: Bool, +parented: Bool, +g: Syntax.GroupCard,
    +a: Maybe<&2, NatLib.Range>, +b: Maybe<&2, NatLib.Range>,
    +scalar_rhs: Bool, +ch: ClockChoice,
    ha: {valid_range_opt(a) == True{} : Bool},
    hb: {valid_range_opt(b) == True{} : Bool}) ->
    {classify(DeclMeta{is_abs, parented, a, g}, scalar_rhs, Some{ch}) ==
     classify(DeclMeta{is_abs, parented, b, g}, scalar_rhs, Some{ch}) : ClassOutcome<Clock>}:
  Equal.trans(ClassOutcome<Clock>,
    classify(DeclMeta{is_abs, parented, a, g}, scalar_rhs, Some{ch}),
    apply_scalar_check(is_abs, scalar_rhs, resolve_choice(ch, parented)),
    classify(DeclMeta{is_abs, parented, b, g}, scalar_rhs, Some{ch}),
    explicit_classification(DeclMeta{is_abs, parented, a, g}, scalar_rhs, ch, ha),
    Equal.sym(ClassOutcome<Clock>,
      classify(DeclMeta{is_abs, parented, b, g}, scalar_rhs, Some{ch}),
      apply_scalar_check(is_abs, scalar_rhs, resolve_choice(ch, parented)),
      explicit_classification(DeclMeta{is_abs, parented, b, g}, scalar_rhs, ch, hb)))

def apply_scalar_check_collection(+is_abs: Bool, +parented: Bool, +scalar_rhs: Bool) ->
    {apply_scalar_check(is_abs, scalar_rhs, collection_clock(parented)) ==
     COk{collection_clock(parented)} : ClassOutcome<Clock>}:
  match is_abs parented scalar_rhs:
    case False{} False{} _: {==}
    case False{} True{} _: {==}
    case True{} False{} False{}: {==}
    case True{} False{} True{}: {==}
    case True{} True{} False{}: {==}
    case True{} True{} True{}: {==}

# Matches Clafer.Behavioral.Initializers.Classification.explicit_collection.
# [proof->req~initializer-clock-selection~1]
def explicit_collection(+meta: DeclMeta, +scalar_rhs: Bool,
    hv: {valid_range_opt(meta_authored(meta)) == True{} : Bool}) ->
    {classify(meta, scalar_rhs, Some{SelColl{}}) ==
     COk{collection_clock(meta_parented(meta))} : ClassOutcome<Clock>}:
  Equal.trans(ClassOutcome<Clock>,
    classify(meta, scalar_rhs, Some{SelColl{}}),
    apply_scalar_check(meta_is_abs(meta), scalar_rhs, collection_clock(meta_parented(meta))),
    COk{collection_clock(meta_parented(meta))},
    explicit_classification(meta, scalar_rhs, SelColl{}, hv),
    apply_scalar_check_collection(meta_is_abs(meta), meta_parented(meta), scalar_rhs))

def apply_scalar_check_instance(+is_abs: Bool, +scalar_rhs: Bool,
    hadm: {Logic.imp_bool(is_abs, scalar_rhs) == True{} : Bool}) ->
    {apply_scalar_check(is_abs, scalar_rhs, CInstBirth{}) ==
     COk{CInstBirth{}} : ClassOutcome<Clock>}:
  match is_abs:
    case False{}: {==}
    case True{}:
      %Equal.sym(Bool, scalar_rhs, True{}, hadm) :
        {apply_scalar_check(True{}, _, CInstBirth{}) == COk{CInstBirth{}} : ClassOutcome<Clock>}
      {==}

# Matches Clafer.Behavioral.Initializers.ClockSelection.instance_elaboration (classifier step).
# [proof->req~initializer-clock-selection~1]
def explicit_instance(+meta: DeclMeta, +scalar_rhs: Bool,
    hv: {valid_range_opt(meta_authored(meta)) == True{} : Bool},
    hadm: {Logic.imp_bool(meta_is_abs(meta), scalar_rhs) == True{} : Bool}) ->
    {classify(meta, scalar_rhs, Some{SelInst{}}) == COk{CInstBirth{}} : ClassOutcome<Clock>}:
  Equal.trans(ClassOutcome<Clock>,
    classify(meta, scalar_rhs, Some{SelInst{}}),
    apply_scalar_check(meta_is_abs(meta), scalar_rhs, CInstBirth{}),
    COk{CInstBirth{}},
    explicit_classification(meta, scalar_rhs, SelInst{}, hv),
    apply_scalar_check_instance(meta_is_abs(meta), scalar_rhs, hadm))

# Matches Clafer.Behavioral.Initializers.ClockSelection.collection_elaboration.
# [proof->req~initializer-clock-selection~1]
def collection_elaboration(+decl_id: Nat, +meta: DeclMeta, +scalar_rhs: Bool, +rhs_id: Nat,
    hv: {valid_range_opt(meta_authored(meta)) == True{} : Bool}) ->
    {elaborate(decl_id, FormInit{}, meta, scalar_rhs, rhs_id, Some{SelColl{}}) ==
     COk{Oblig{decl_id, origin_of_parented(meta_parented(meta)),
       init_clock_of_clock(collection_clock(meta_parented(meta))), rhs_id}} :
     ClassOutcome<Obligation>}:
  %Equal.sym(ClassOutcome<Clock>,
     classify(meta, scalar_rhs, Some{SelColl{}}),
     COk{collection_clock(meta_parented(meta))},
     explicit_collection(meta, scalar_rhs, hv)) :
    {wrap_obligation(decl_id, origin_of_parented(meta_parented(meta)), rhs_id, _) ==
     COk{Oblig{decl_id, origin_of_parented(meta_parented(meta)),
       init_clock_of_clock(collection_clock(meta_parented(meta))), rhs_id}} :
     ClassOutcome<Obligation>}
  {==}

# Matches Clafer.Behavioral.Initializers.ClockSelection.instance_elaboration.
# [proof->req~initializer-clock-selection~1]
def instance_elaboration(+decl_id: Nat, +meta: DeclMeta, +scalar_rhs: Bool, +rhs_id: Nat,
    hv: {valid_range_opt(meta_authored(meta)) == True{} : Bool},
    hadm: {Logic.imp_bool(meta_is_abs(meta), scalar_rhs) == True{} : Bool}) ->
    {elaborate(decl_id, FormInit{}, meta, scalar_rhs, rhs_id, Some{SelInst{}}) ==
     COk{Oblig{decl_id, origin_of_parented(meta_parented(meta)), ICInstanceBirth{}, rhs_id}} :
     ClassOutcome<Obligation>}:
  %Equal.sym(ClassOutcome<Clock>,
     classify(meta, scalar_rhs, Some{SelInst{}}),
     COk{CInstBirth{}},
     explicit_instance(meta, scalar_rhs, hv, hadm)) :
    {wrap_obligation(decl_id, origin_of_parented(meta_parented(meta)), rhs_id, _) ==
     COk{Oblig{decl_id, origin_of_parented(meta_parented(meta)), ICInstanceBirth{}, rhs_id}} :
     ClassOutcome<Obligation>}
  {==}

# Matches Clafer.Behavioral.Initializers.ClockSelection.constant_unchanged.
# [proof->req~initializer-clock-selection~1]
def constant_elaborate_ignores_choice(+d: Nat, +meta: DeclMeta, +scalar_rhs: Bool, +rhs_id: Nat,
    +ch1: Maybe<&2, ClockChoice>, +ch2: Maybe<&2, ClockChoice>) ->
    {elaborate(d, FormConst{}, meta, scalar_rhs, rhs_id, ch1) ==
     elaborate(d, FormConst{}, meta, scalar_rhs, rhs_id, ch2) : ClassOutcome<Obligation>}:
  {==}

# Law 16: explicit collection clock resolves without scalar admission AND constant `=`
# ignores any clock choice.
# [proof->req~initializer-clock-selection~1]
def classification_explicit_collection_and_constant(
    +d: Nat, +meta: DeclMeta, +scalar_rhs: Bool, +rhs_id: Nat,
    +ch1: Maybe<&2, ClockChoice>, +ch2: Maybe<&2, ClockChoice>,
    hv: {valid_range_opt(meta_authored(meta)) == True{} : Bool}) ->
    Logic.And(
      {classify(meta, scalar_rhs, Some{SelColl{}}) ==
       COk{collection_clock(meta_parented(meta))} : ClassOutcome<Clock>},
      {elaborate(d, FormConst{}, meta, scalar_rhs, rhs_id, ch1) ==
       elaborate(d, FormConst{}, meta, scalar_rhs, rhs_id, ch2) : ClassOutcome<Obligation>}):
  (explicit_collection(meta, scalar_rhs, hv),
   constant_elaborate_ignores_choice(d, meta, scalar_rhs, rhs_id, ch1, ch2))

# Invalid explicit authored ranges are rejected before clock choice or scalar check.
# [proof->req~initializer-clock-selection~1]
def invalid_range_rejected(+is_abs: Bool, +parented: Bool, +r: NatLib.Range,
    +g: Syntax.GroupCard, +scalar_rhs: Bool, +ch: Maybe<&2, ClockChoice>,
    hinv: {NatLib.valid_range_bool(r) == False{} : Bool}) ->
    {classify(DeclMeta{is_abs, parented, Some{r}, g}, scalar_rhs, ch) ==
     CErr{DInvalidMult{}} : ClassOutcome<Clock>}:
  %Equal.sym(Bool, NatLib.valid_range_bool(r), False{}, hinv) :
    {classify_valid(_, is_abs, parented, Some{r}, g, scalar_rhs, ch) ==
     CErr{DInvalidMult{}} : ClassOutcome<Clock>}
  {==}

# Refinement inheritance preserves compiled clock and RHS (Classification.inherit_clock/rhs).
# [proof->req~behavioral-initializer-contract~1]
def inherit_preserves_clock(+o: Obligation, +refined: NatLib.Range) ->
    {oblig_clock(inherit_obligation(o, refined)) == oblig_clock(o) : InitClock}:
  {==}

# [proof->req~behavioral-initializer-contract~1]
def inherit_preserves_rhs(+o: Obligation, +refined: NatLib.Range) ->
    {oblig_rhs(inherit_obligation(o, refined)) == oblig_rhs(o) : Nat}:
  {==}

# ---------------------------------------------------------------------------
# 5. Concrete classification matrix checks (matching Classification.default_and_abstract_matrix)
# ---------------------------------------------------------------------------

def default_and_abstract_matrix_bool() -> Bool:
  +r_2_2: NatLib.Range = NatLib.Range{2n, NatLib.Finite{2n}}
  +r_1_inf: NatLib.Range = NatLib.Range{1n, NatLib.Unbounded{}}
  +r_2_1: NatLib.Range = NatLib.Range{2n, NatLib.Finite{1n}}
  +r_0_3: NatLib.Range = NatLib.Range{0n, NatLib.Finite{3n}}
  +r_3_3: NatLib.Range = NatLib.Range{3n, NatLib.Finite{3n}}
  Bool.and(NatLib.range_eq(Syntax.group_card_child_default(Syntax.GOpt{}), NatLib.optional()),
    Bool.and(NatLib.range_eq(Syntax.group_card_child_default(Syntax.GBounds{NatLib.unrestricted()}), NatLib.mandatory()),
      Bool.and(outcome_clock_eq(classify(DeclMeta{True{}, True{}, None{}, Syntax.GOpt{}}, True{}, None{}), COk{CInstBirth{}}),
        Bool.and(outcome_clock_eq(classify(DeclMeta{True{}, True{}, Some{NatLib.unrestricted()}, Syntax.GOpt{}}, False{}, None{}), COk{CParBirth{}}),
          Bool.and(outcome_clock_eq(classify(DeclMeta{True{}, False{}, None{}, Syntax.GOpt{}}, True{}, None{}), COk{CInstBirth{}}),
            Bool.and(outcome_clock_eq(classify(DeclMeta{True{}, False{}, Some{NatLib.unrestricted()}, Syntax.GOpt{}}, False{}, None{}), COk{CGlobZero{}}),
              Bool.and(outcome_clock_eq(classify(DeclMeta{True{}, False{}, Some{NatLib.optional()}, Syntax.GOpt{}}, True{}, None{}), CErr{DParentlessMult{}}),
                Bool.and(outcome_clock_eq(classify(DeclMeta{True{}, False{}, Some{r_2_2}, Syntax.GOpt{}}, False{}, None{}), CErr{DParentlessMult{}}),
                  Bool.and(outcome_clock_eq(classify(DeclMeta{True{}, False{}, Some{r_1_inf}, Syntax.GOpt{}}, True{}, None{}), CErr{DParentlessMult{}}),
                    Bool.and(outcome_clock_eq(classify(DeclMeta{True{}, True{}, None{}, Syntax.GOpt{}}, False{}, None{}), CErr{DScalarNotEst{}}),
                      Bool.and(outcome_clock_eq(classify(DeclMeta{False{}, True{}, Some{NatLib.optional()}, Syntax.GOpt{}}, False{}, None{}), COk{CInstBirth{}}),
                        Bool.and(outcome_clock_eq(classify(DeclMeta{False{}, True{}, Some{r_2_1}, Syntax.GOpt{}}, True{}, None{}), CErr{DInvalidMult{}}),
                          Bool.and(outcome_clock_eq(classify(DeclMeta{True{}, False{}, Some{r_0_3}, Syntax.GOpt{}}, True{}, Some{SelInst{}}), COk{CInstBirth{}}),
                            Bool.and(outcome_clock_eq(classify(DeclMeta{True{}, False{}, Some{r_0_3}, Syntax.GOpt{}}, False{}, Some{SelInst{}}), CErr{DScalarNotEst{}}),
                              Bool.and(outcome_clock_eq(classify(DeclMeta{True{}, False{}, Some{r_0_3}, Syntax.GOpt{}}, False{}, Some{SelColl{}}), COk{CGlobZero{}}),
                                Bool.and(outcome_clock_eq(classify(DeclMeta{False{}, True{}, Some{r_3_3}, Syntax.GOpt{}}, False{}, Some{SelInst{}}), COk{CInstBirth{}}),
                                  outcome_clock_eq(classify(DeclMeta{False{}, True{}, Some{NatLib.optional()}, Syntax.GOpt{}}, False{}, Some{SelColl{}}), COk{CParBirth{}})))))))))))))))))

# [utest->req~behavioral-initializer-contract~1]
# [utest->req~initializer-clock-selection~1]
def default_and_abstract_matrix() -> {default_and_abstract_matrix_bool() == True{} : Bool}:
  {==}
