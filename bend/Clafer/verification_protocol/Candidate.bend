import Base
import ./Protocol.bend as Protocol
import ../structural_semantics/Core.bend as Core

# SoSyM §6.1–6.2; Clafer.Verification.Protocol:
# Pure executable single-site mutation target with zero proofs. Flipping
# the duplicate-link toggle skips only step 4 while keeping this module
# well-typed and kernel-verified.

# [impl->req~clafer-finite-checker~1]
def reject_duplicate_links() -> Bool:
  True{}

def selected_step4(+n: Nat, +m: Core.Core<n>, +r: Protocol.RawCandidate,
    +hroot: {Protocol.mem_nat(Protocol.raw_root(r),Protocol.raw_objects(r)) == True{} : Bool},
    enforce_nodup: Bool) -> Protocol.VerifyResult:
  match enforce_nodup:
    case True{}:
      Protocol.verify_step4(n,m,r,hroot,
        Bool.and(Protocol.nodup_link(Protocol.raw_containment(r)),
          Protocol.nodup_link(Protocol.raw_references(r))))
    case False{}:
      Protocol.verify_step5(n,m,r,hroot,Protocol.all_classes_known(n,m,r))

def selected_step3(+n: Nat, +m: Core.Core<n>, +r: Protocol.RawCandidate,
    +hroot: {Protocol.mem_nat(Protocol.raw_root(r),Protocol.raw_objects(r)) == True{} : Bool},
    ok: Bool) -> Protocol.VerifyResult:
  match ok:
    case False{}: Protocol.Malformed{Protocol.DuplicateMembership{}}
    case True{}: selected_step4(n,m,r,hroot,reject_duplicate_links())

def selected_step2(+n: Nat, +m: Core.Core<n>, +r: Protocol.RawCandidate,
    +b: Bool, hb: {Protocol.mem_nat(Protocol.raw_root(r),Protocol.raw_objects(r)) == b : Bool}) ->
    Protocol.VerifyResult:
  match b:
    case False{}: Protocol.Malformed{Protocol.MissingRoot{}}
    case True{}: selected_step3(n,m,r,hb,Protocol.nodup_member(Protocol.raw_members(r)))

def selected_step1(+n: Nat, +m: Core.Core<n>, +r: Protocol.RawCandidate, ok: Bool) ->
    Protocol.VerifyResult:
  match ok:
    case False{}: Protocol.Malformed{Protocol.DuplicateObject{}}
    case True{}:
      selected_step2(n,m,r,Protocol.mem_nat(Protocol.raw_root(r),Protocol.raw_objects(r)),{==})

# [impl->req~clafer-finite-checker~1]
# [impl->req~clafer-checker-witnesses~1]
def selected_verify(+n: Nat, +m: Core.Core<n>, +r: Protocol.RawCandidate) ->
    Protocol.VerifyResult:
  selected_step1(n,m,r,Protocol.nodup_nat(Protocol.raw_objects(r)))
