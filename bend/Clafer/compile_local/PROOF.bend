import Base
import ./LAWS.bend as Laws
import ./Id.bend as ImplId
import ./Bank.bend as ImplBank
import ./Key.bend as ImplKey
import ./Inventory.bend as ImplInventory
import ./Candidate.bend as Candidate
import ./Fixture.bend as Fixture

def Laws.id_same_set_valued(C,family,c,m,p,q):
  ImplId.same_set_valued(C,family,c,m,p,q)

def Laws.id_same_inverse(C,family,c,p,q):
  ImplId.same_inverse(C,family,c,p,q)

def Laws.id_same_commutation(C,family,c,p1,p2,r1,r2):
  ImplId.same_commutation(C,family,c,p1,p2,r1,r2)

def Laws.id_same_key(C,family,c,s1,s2,p1,p2):
  ImplId.same_key(C,family,c,s1,s2,p1,p2)

def Laws.id_empty_owner_no_local(C,family,r,guards,id,at_r):
  ImplId.empty_owner_no_local(C,family,r,guards,id,at_r)

def Laws.bank_admission(C,family,rows,endpoints):
  ImplBank.admission(C,family,rows,endpoints)

def Laws.key_arg(C,family):
  ImplKey.arg(C,family)

def Laws.key_argument_owner(C,family):
  ImplKey.argument_owner(C,family)

def Laws.key_same_bag_owner(C,family):
  ImplKey.same_bag_owner(C,family)

def Laws.key_unique(C,family):
  ImplKey.key_unique(C,family)

def Laws.key_well_formed(C,family):
  ImplKey.well_formed(C,family)

def Laws.inventory_inclusion_complete(C,family,c,slot):
  ImplInventory.inclusion_complete(C,family,c,slot)

def Laws.inventory_local_complete(C,family,c,row,same,original,member):
  ImplInventory.local_complete(C,family,c,row,same,original,member)

def Laws.inventory_classify(C,family,id,row,same):
  ImplInventory.classify(C,family,id,row,same)

def Laws.candidate_bank_exact():
  Fixture.original_exact()

def Laws.candidate_key_valid(keep):
  Candidate.key_valid(keep)

def Laws.fixture_admitted():
  Fixture.admitted()

def Laws.fixture_well_formed():
  Fixture.well_formed()

def Laws.fixture_all_six_classified():
  Fixture.all_six_classified()

def Laws.fixture_bag_target_not_ordinary(bad):
  Fixture.bag_target_not_ordinary(bad)

def Laws.fixture_bag_no_key(bad):
  Fixture.bag_no_key(bad)

def Laws.fixture_root_no_local(id,at_root):
  Fixture.root_no_local(id,at_root)

def Laws.fixture_parallel_same_endpoints():
  Fixture.parallel_same_endpoints()

def Laws.fixture_parallel_maps_distinct(same):
  Fixture.parallel_maps_distinct(same)

def Laws.fixture_permuted_ordered_rejected(same):
  Fixture.permuted_ordered_rejected(same)

def Laws.fixture_permuted_same_bag():
  Fixture.permuted_same_bag()

def Laws.fixture_changed_bag_rejected(bag):
  Fixture.changed_bag_rejected(bag)

def Laws.fixture_changed_formula_rejected(same):
  Fixture.changed_formula_rejected(same)

def Laws.observations():
  {==}

def main() -> Nat:
  Zero{}
