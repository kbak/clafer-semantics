import Base
import ./Data.bend as Syntax
import ./Defaults.bend as Defaults
import ./SourceFixture.bend as Source
import ../../DPGraph/signature/Vocabulary.bend as Bounds

# [proof->req~clafer-input-wellformedness~1]
def first_defaults() -> Defaults.Defaults(Source.first(),Some{Source.root()},Some{Source.second()}):
  ({==},({==},{==}))

def second_defaults() -> Defaults.Defaults(Source.second(),Some{Source.root()},None{}):
  ({==},({==},{==}))

def override_defaults() -> Defaults.Defaults(Source.leaf(),Some{Source.first()},None{}):
  ({==},({==},{==}))

def inherited_abstract() -> Defaults.Defaults(Source.abstract_child(),Some{Source.abstract_parent()},None{}):
  ({==},({==},{==}))

def inherited_group() -> {Syntax.effective_group(Syntax.group(Defaults.apply(Source.first(),Some{Source.root()},Some{Source.second()}))) == Syntax.Opt{} : Syntax.GroupCard}:
  {==}

def override() -> {Syntax.effective_multiplicity(Syntax.multiplicity(Defaults.apply(Source.leaf(),Some{Source.first()},None{}))) == Source.override_range() : Bounds.Range}:
  {==}

def abstract() -> {Syntax.abstract(Defaults.apply(Source.abstract_child(),Some{Source.abstract_parent()},None{})) == True{} : Bool}:
  {==}

# Equal interval values do not erase authored keyword provenance.
# [proof->req~clafer-resolved-syntax~1]
def equal_ranges() -> {Defaults.group_range(Syntax.Opt{}) == Defaults.group_range(Syntax.Numeric{Source.unrestricted()}) : Bounds.Range}:
  {==}

def opt_child() -> {Defaults.child_default(Syntax.Opt{}) == Source.optional() : Bounds.Range}:
  {==}

def numeric_child() -> {Defaults.child_default(Syntax.Numeric{Source.unrestricted()}) == Source.one() : Bounds.Range}:
  {==}

# The authored Opt group overrides a different effective super group.
# [proof->req~clafer-input-wellformedness~1]
def authored_group_override() -> Defaults.Defaults(Source.second(),Some{Source.root()},Some{Source.abstract_parent()}):
  ({==},({==},{==}))
