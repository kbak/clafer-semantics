import Base
import ../semantic/Function.bend as Fn
import ../semantic/Fixture.bend as Logic
import ../span/Span.bend as Raw
import ../admitted/Span.bend as Ends
import ../admitted/Pair.bend as Pair
import ../support/Core.bend as Key
import ../support/Fixture.bend as Support
import ../family/Family.bend as Family
import ../predicates/Unary.bend as Unary
import ../isomorphism/Iso.bend as Iso
import ../bagkeys/Fiber.bend as Fiber
import ../bagkeys/Bag.bend as Bag
import ../bagkeys/Members.bend as Members
import ../bagkeys/Meaning.bend as Meaning
import ../bagkeys/Transport.bend as Transport
import ../signature/Index.bend as Index
import ./Function.bend as Function
import ./Tuple.bend as Tuple
import ./Selection.bend as Selection
import ./Normalize.bend as Normalize
import ./Family.bend as FunctionalFamily
import ./Fixture.bend as Fixture
import ./LAWS.bend as Laws

# [proof->req~predicate-key-functional~1]
def Laws.function_total(A,B,f):
  Function.total(A,B,f)

# [proof->req~predicate-key-functional~1]
def Laws.function_single(A,B,f):
  Function.single(A,B,f)

# [proof->req~predicate-key-functional~1]
def Laws.function_valid(A,B,f,live):
  Function.valid(A,B,f,live)

# [proof->req~predicate-key-functional~1]
def Laws.function_bag_to_value(A,B,f,a,b,e):
  Function.bag_to_value(A,B,f,a,b,e)

# [proof->req~predicate-key-functional~1]
def Laws.function_bag_of_value(A,B,f,a,b,same):
  Function.bag_of_value(A,B,f,a,b,same)

# [proof->req~predicate-key-functional~1]
def Laws.tuple_key_to_injective(N,A,B,f,key):
  Tuple.key_to_injective(N,A,B,f,key)

# [proof->req~predicate-key-functional~1]
def Laws.tuple_key_of_injective(N,A,B,f,injective):
  Tuple.key_of_injective(N,A,B,f,injective)

# [proof->req~predicate-key-functional~1]
def Laws.tuple_of_subsingleton(N,A,B,f,single):
  Tuple.of_subsingleton(N,A,B,f,single)

# [proof->req~predicate-key-functional~1]
def Laws.tuple_zero_to_subsingleton(A,B,f,injective):
  Tuple.zero_to_subsingleton(A,B,f,injective)

# [proof->req~predicate-key-functional~1]
def Laws.selection_choose(A,B,H,q,total,target):
  Selection.choose(A,B,H,q,total,target)

# [proof->req~predicate-key-functional~1]
def Laws.selection_realize(A,B,H,q,selected):
  Selection.realize(A,B,H,q,selected)

# [proof->req~predicate-key-functional~1]
def Laws.selection_unique(A,B,H,I,q,key,a,single,respect,selected,x,source):
  Selection.unique(A,B,H,I,q,key,a,single,respect,selected,x,source)

# [proof->req~predicate-key-functional~1]
def Laws.selection_selection_same(A,B,H,I,q,key,a,single,respect,left,right):
  Selection.selection_same(A,B,H,I,q,key,a,single,respect,left,right)

# [proof->req~predicate-key-functional~1]
def Laws.normalize_iso(A,B,H,I,q,key,f,cert,respect,single):
  Normalize.iso(A,B,H,I,q,key,f,cert,respect,single)

# [proof->req~predicate-key-functional~1]
def Laws.normalize_total(A,B,H,q,f,cert):
  Normalize.total(A,B,H,q,f,cert)

# [proof->req~predicate-key-functional~1]
def Laws.normalize_red_forward(A,B,H,q,f,a,b,cert,red):
  Normalize.red_forward(A,B,H,q,f,a,b,cert,red)

# [proof->req~predicate-key-functional~1]
def Laws.normalize_red_backward(A,B,H,q,f,a,b,cert,value):
  Normalize.red_backward(A,B,H,q,f,a,b,cert,value)

# [proof->req~predicate-key-functional~1]
def Laws.normalize_realize(A,B,H,q,f,cert,target):
  Normalize.realize(A,B,H,q,f,cert,target)

# [proof->req~predicate-key-functional~1]
def Laws.family_key_to_tuple(N,A,B,H,I,q,f,isos,key):
  FunctionalFamily.key_to_tuple(N,A,B,H,I,q,f,isos,key)

# [proof->req~predicate-key-functional~1]
def Laws.family_key_of_tuple(N,A,B,H,I,q,f,isos,injective):
  FunctionalFamily.key_of_tuple(N,A,B,H,I,q,f,isos,injective)

# [proof->req~predicate-key-functional~1]
def Laws.family_normalizations(N,A,B,H,I,q,f,inputs):
  FunctionalFamily.normalizations(N,A,B,H,I,q,f,inputs)

# [proof->req~predicate-key-functional~1]
def Laws.faithful_key():
  Fixture.faithful_key()

# [proof->req~predicate-key-functional~1]
def Laws.spouses_rejected(key):
  Fixture.spouses_rejected(key)

# [proof->req~predicate-key-functional~1]
def Laws.collapsed_rejected(key):
  Fixture.collapsed_rejected(key)

# [proof->req~predicate-key-functional~1]
def Laws.duplicate_total(f):
  Fixture.duplicate_total(f)

# [proof->req~predicate-key-functional~1]
def Laws.duplicate_single(f):
  Fixture.duplicate_single(f)

# [proof->req~predicate-key-functional~1]
def Laws.duplicate_valid(f,live):
  Fixture.duplicate_valid(f,live)

# [proof->req~predicate-key-functional~1]
def Laws.duplicate_certificate(f):
  Fixture.duplicate_certificate(f)

# [proof->req~predicate-key-functional~1]
def Laws.duplicate_iso(f):
  Fixture.duplicate_iso(f)

# [proof->req~predicate-key-functional~1]
def Laws.empty_injective(N,B,f):
  Fixture.empty_injective(N,B,f)

# [proof->req~predicate-key-functional~1]
def Laws.unit_injective(N,B,f):
  Fixture.unit_injective(N,B,f)

# [proof->req~predicate-key-functional~1]
def Laws.zero_unit():
  Fixture.zero_unit()

# [proof->req~predicate-key-functional~1]
def Laws.zero_bool_rejected(injective):
  Fixture.zero_bool_rejected(injective)

# [proof->req~predicate-key-functional~1]
def Laws.natural_injective():
  Fixture.natural_injective()

# [proof->req~predicate-key-functional~1]
def Laws.natural_key():
  Fixture.natural_key()

# [proof->req~predicate-key-functional~1]
def Laws.candidate_key():
  Tuple.key_of_injective(Fixture.Field,Bool,Fixture.Target,Fixture.triple(),a => b => same => Fixture.date_injective(a,b,same(Fixture.DateField{})))

# [proof->req~predicate-key-functional~1]
def Laws.triple_valid():
  Fixture.triple_valid()

# [proof->req~predicate-key-functional~1]
def Laws.selected(a):
  Fixture.selected(a)

# [proof->req~predicate-key-functional~1]
def Laws.selected_value(a):
  {==}

# [proof->req~predicate-key-functional~1]
def Laws.normalized_value(a):
  {==}

# [proof->req~predicate-key-functional~1]
def Laws.duplicate_image(x):
  {==}

# [proof->req~predicate-key-functional~1]
def Laws.natural_value(n):
  {==}

# [proof->req~predicate-examples~1]
def Laws.observations():
  {==}
