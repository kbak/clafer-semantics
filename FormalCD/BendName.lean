module

public import FormalCD.Basic

/-! Scalar-valid native names have exactly the ordinary String domain. Text
identity excludes the admission certificate; there is no alphabet or length bound. -/

@[expose] public section
namespace FormalCD.BendName

-- [impl->req~formalcd-structure~1]
def scalar (n : UInt32) : Bool :=
  decide (n < 1114112) && (decide (n < 55296) || decide (57344 ≤ n))

-- [proof->req~formalcd-structure~1]
theorem scalar_exact (n : UInt32) : scalar n = true ↔ isValidChar n := by
  simp only [scalar, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true]
  change (n.toNat < 1114112 ∧ (n.toNat < 55296 ∨ 57344 ≤ n.toNat)) ↔
    (n.toNat < 55296 ∨ (57343 < n.toNat ∧ n.toNat < 1114112))
  omega

noncomputable def valid : List UInt32 → Bool
  | [] => true
  | n :: ns => scalar n && valid ns

-- [proof->req~formalcd-structure~1]
theorem valid_exact (ns : List UInt32) : valid ns = true ↔ ∀ n ∈ ns, isValidChar n := by
  induction ns with
  | nil => simp [valid]
  | cons n ns ih => simp [valid, scalar_exact, ih]

-- [impl->req~formalcd-structure~1]
structure Name where
  text : List UInt32
  admitted : valid text = true

def chars (ns : List UInt32) (h : ∀ n ∈ ns, isValidChar n) : List Char :=
  ns.attach.map (fun n => ⟨n.val, h n.val n.property⟩)

@[simp] theorem chars_codes (ns : List UInt32) (h) : (chars ns h).map Char.val = ns := by
  simp [chars, List.map_map]

@[simp] theorem codes_chars (cs : List Char) :
    chars (cs.map Char.val) (by intro n hn; obtain ⟨c,_,rfl⟩ := List.mem_map.mp hn; exact c.valid) = cs := by
  apply (List.map_inj_right (f := Char.val) (by intro a b h; cases a; cases b; cases h; rfl)).mp
  simp

-- [impl->req~formalcd-structure~1]
def decode (n : Name) : String := String.ofList (chars n.text ((valid_exact _).mp n.admitted))

def encode (s : String) : Name :=
  ⟨s.toList.map Char.val, (valid_exact _).mpr (by
    intro n hn
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hn
    exact c.valid)⟩

-- [proof->req~formalcd-structure~1]
@[simp] theorem decode_encode (s : String) : decode (encode s) = s := by
  simp [decode, encode, codes_chars]

-- [proof->req~formalcd-structure~1]
@[simp] theorem encode_decode (n : Name) : encode (decode n) = n := by
  cases n with
  | mk text admitted =>
    simp only [encode, decode, String.toList_ofList, chars_codes]

-- [proof->req~formalcd-structure~1]
def stringEquiv : Name ≃ String where
  toFun := decode
  invFun := encode
  left_inv := encode_decode
  right_inv := decode_encode

-- [impl->req~formalcd-naming~1]
def Same (a b : Name) : Prop := a.text = b.text

-- [proof->req~formalcd-naming~1]
theorem same_exact (a b : Name) : Same a b ↔ decode a = decode b := by
  constructor
  · intro h
    cases a; cases b
    simp only [Same] at h
    cases h
    rfl
  · intro h
    exact congrArg Name.text (stringEquiv.injective h)

-- [proof->req~formalcd-naming~1]
theorem inclusion_exact : decode (encode "isA") = "isA" := decode_encode _

end FormalCD.BendName
