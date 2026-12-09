import Base
import ./Fixture.bend as Fixture
import ./Candidate.bend as Candidate
import ../vocabulary/Formula.bend as Formula
import ../../DPGraph/semantic/Fixture.bend as Logic

# Keep this first: changing identity to argument-bag equality must fail this
# semantic full-binding rule while leaving Candidate itself well typed.
# [proof->req~formalcd-formula-identity~1]
def full_identity_sound(+a: Bool,+b: Bool,accepted: {Candidate.full_identity(a,b) == True{} : Bool}) ->
    Formula.Same(Fixture.Symbol,Fixture.vertices,Fixture.edges,Bool,Fixture.Edge,Fixture.full(a),Fixture.full(b)):
  Fixture.identity_sound(a,b,accepted)

# [proof->req~formalcd-formula-identity~1]
def full_identity_complete(+a: Bool,+b: Bool,same: Formula.Same(Fixture.Symbol,Fixture.vertices,Fixture.edges,Bool,Fixture.Edge,Fixture.full(a),Fixture.full(b))) ->
    {Candidate.full_identity(a,b) == True{} : Bool}:
  Fixture.identity_complete(a,b,same)

# The three finite banks have the exact original key meanings.
# [proof->req~formalcd-realization-boundaries~1]
def empty_checker_sound(accepted: {Candidate.key_check([]) == True{} : Bool}) -> Fixture.LiteralKey(Empty,Fixture.empty_packet()):
  Fixture.empty_key()

# [proof->req~formalcd-realization-boundaries~1]
def positive_checker_sound(accepted: {Candidate.key_check([True{}]) == True{} : Bool}) -> Fixture.LiteralKey(Unit,Fixture.positive_packet()):
  Fixture.positive_key()

# [proof->req~formalcd-realization-boundaries~1]
def collision_checker_sound(accepted: {Candidate.key_check([False{},True{}]) == True{} : Bool}) -> Fixture.LiteralKey(Bool,Fixture.collision_packet()):
  Logic.absurd(Fixture.LiteralKey(Bool,Fixture.collision_packet()),Logic.false_true(accepted))

# [proof->req~formalcd-realization-boundaries~1]
def empty_checker_complete(key: Fixture.LiteralKey(Empty,Fixture.empty_packet())) -> {Candidate.key_check([]) == True{} : Bool}:
  {==}

# [proof->req~formalcd-realization-boundaries~1]
def positive_checker_complete(key: Fixture.LiteralKey(Unit,Fixture.positive_packet())) -> {Candidate.key_check([True{}]) == True{} : Bool}:
  {==}

# [proof->req~formalcd-realization-boundaries~1]
def collision_checker_complete(key: Fixture.LiteralKey(Bool,Fixture.collision_packet())) -> {Candidate.key_check([False{},True{}]) == True{} : Bool}:
  Logic.absurd({Candidate.key_check([False{},True{}]) == True{} : Bool},Fixture.collision_not_key(key))
