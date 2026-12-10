import Base
import ./SourceFixture.bend as Source
import ./Occurrence.bend as Occurrence
import ./ProofHelpers.bend as Helper
import ../syntax/Context.bend as Context
import ../syntax/Data.bend as Syntax
import ../syntax/Lists.bend as Lists
import ../syntax/Traversal.bend as Traversal
import ../../DPGraph/signature/Index.bend as Index

# Explicit lookup inverse for all nine original occurrences, including their
# distinct resolved IDs. It discharges selection without a validity premise.

def i0() -> Occurrence.At(Source.original()):
  Index.ZeroIndex{}

def i1() -> Occurrence.At(Source.original()):
  Index.NextIndex{Index.ZeroIndex{}}

def i2() -> Occurrence.At(Source.original()):
  Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}

def i3() -> Occurrence.At(Source.original()):
  Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}

def i4() -> Occurrence.At(Source.original()):
  Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}

def i5() -> Occurrence.At(Source.original()):
  Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}

def i6() -> Occurrence.At(Source.original()):
  Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}

def i7() -> Occurrence.At(Source.original()):
  Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}

def i8() -> Occurrence.At(Source.original()):
  Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}

def recover(value: Nat) -> Maybe<&2,Occurrence.At(Source.original())>:
  match value:
    case 0n: Some{i0()}
    case 1n+rest0:
      match rest0:
        case 0n: Some{i1()}
        case 1n+rest1:
          match rest1:
            case 0n: Some{i2()}
            case 1n+rest2:
              match rest2:
                case 0n: Some{i3()}
                case 1n+rest3:
                  match rest3:
                    case 0n: Some{i4()}
                    case 1n+rest4:
                      match rest4:
                        case 0n: Some{i6()}
                        case 1n+rest5:
                          match rest5:
                            case 0n: Some{i8()}
                            case 1n+rest6:
                              match rest6:
                                case 0n: Some{i5()}
                                case 1n+rest7:
                                  match rest7:
                                    case 0n: Some{i7()}
                                    case 1n+rest8:
                                      None{}

def recover_option(value: Maybe<&2,Context.DeclId>) -> Maybe<&2,Occurrence.At(Source.original())>:
  match value:
    case None{}: None{}
    case Some{id}: recover(Context.decl_value(id))

def recover_index(+i: Occurrence.At(Source.original())) -> {recover(Context.decl_value(Occurrence.id(Source.original(),i))) == Some{i} : Maybe<&2,Occurrence.At(Source.original())>}:
  match i:
    case Index.ZeroIndex{}:
      {==}
    case Index.NextIndex{ir}:
      match ir:
        case Index.ZeroIndex{}:
          {==}
        case Index.NextIndex{irr}:
          match irr:
            case Index.ZeroIndex{}:
              {==}
            case Index.NextIndex{irrr}:
              match irrr:
                case Index.ZeroIndex{}:
                  {==}
                case Index.NextIndex{irrrr}:
                  match irrrr:
                    case Index.ZeroIndex{}:
                      {==}
                    case Index.NextIndex{irrrrr}:
                      match irrrrr:
                        case Index.ZeroIndex{}:
                          {==}
                        case Index.NextIndex{irrrrrr}:
                          match irrrrrr:
                            case Index.ZeroIndex{}:
                              {==}
                            case Index.NextIndex{irrrrrrr}:
                              match irrrrrrr:
                                case Index.ZeroIndex{}:
                                  {==}
                                case Index.NextIndex{irrrrrrrr}:
                                  match irrrrrrrr:
                                    case Index.ZeroIndex{}:
                                      {==}
                                    case Index.NextIndex{irrrrrrrrr}:
                                      match irrrrrrrrr:

def recover_optional(+i: Maybe<&2,Occurrence.At(Source.original())>) -> {recover_option(Occurrence.option_id(Source.original(),i)) == i : Maybe<&2,Occurrence.At(Source.original())>}:
  match i:
    case None{}: {==}
    case Some{j}: recover_index(j)

def select(+picked: Maybe<&2,Occurrence.At(Source.original())>,+expected: Maybe<&2,Occurrence.At(Source.original())>,same: {Occurrence.option_id(Source.original(),picked) == Occurrence.option_id(Source.original(),expected) : Maybe<&2,Context.DeclId>}) ->
    {Occurrence.option_decl(Source.original(),picked) == Occurrence.option_decl(Source.original(),expected) : Maybe<&2,Syntax.Declaration>}:
  Equal.cong(Maybe<&2,Occurrence.At(Source.original())>,Maybe<&2,Syntax.Declaration>,x => Occurrence.option_decl(Source.original(),x),picked,expected,
    Equal.trans(Maybe<&2,Occurrence.At(Source.original())>,picked,recover_option(Occurrence.option_id(Source.original(),picked)),expected,
      Equal.sym(Maybe<&2,Occurrence.At(Source.original())>,recover_option(Occurrence.option_id(Source.original(),picked)),picked,recover_optional(picked)),
      Equal.trans(Maybe<&2,Occurrence.At(Source.original())>,recover_option(Occurrence.option_id(Source.original(),picked)),recover_option(Occurrence.option_id(Source.original(),expected)),expected,
        Equal.cong(Maybe<&2,Context.DeclId>,Maybe<&2,Occurrence.At(Source.original())>,recover_option,Occurrence.option_id(Source.original(),picked),Occurrence.option_id(Source.original(),expected),same),recover_optional(expected))))

def absent0(member: Lists.Member(Context.DeclId,Context.DeclId{0n},[Context.DeclId{1n},Context.DeclId{2n},Context.DeclId{3n},Context.DeclId{4n},Context.DeclId{7n},Context.DeclId{5n},Context.DeclId{8n},Context.DeclId{6n}])) -> Empty:
  match member:
    case Inl{same}: Helper.not_id(0n,1n,{==},same)
    case Inr{later}:
      match later:
        case Inl{same}: Helper.not_id(0n,2n,{==},same)
        case Inr{later}:
          match later:
            case Inl{same}: Helper.not_id(0n,3n,{==},same)
            case Inr{later}:
              match later:
                case Inl{same}: Helper.not_id(0n,4n,{==},same)
                case Inr{later}:
                  match later:
                    case Inl{same}: Helper.not_id(0n,7n,{==},same)
                    case Inr{later}:
                      match later:
                        case Inl{same}: Helper.not_id(0n,5n,{==},same)
                        case Inr{later}:
                          match later:
                            case Inl{same}: Helper.not_id(0n,8n,{==},same)
                            case Inr{later}:
                              match later:
                                case Inl{same}: Helper.not_id(0n,6n,{==},same)
                                case Inr{later}:
                                  later

def absent1(member: Lists.Member(Context.DeclId,Context.DeclId{1n},[Context.DeclId{2n},Context.DeclId{3n},Context.DeclId{4n},Context.DeclId{7n},Context.DeclId{5n},Context.DeclId{8n},Context.DeclId{6n}])) -> Empty:
  match member:
    case Inl{same}: Helper.not_id(1n,2n,{==},same)
    case Inr{later}:
      match later:
        case Inl{same}: Helper.not_id(1n,3n,{==},same)
        case Inr{later}:
          match later:
            case Inl{same}: Helper.not_id(1n,4n,{==},same)
            case Inr{later}:
              match later:
                case Inl{same}: Helper.not_id(1n,7n,{==},same)
                case Inr{later}:
                  match later:
                    case Inl{same}: Helper.not_id(1n,5n,{==},same)
                    case Inr{later}:
                      match later:
                        case Inl{same}: Helper.not_id(1n,8n,{==},same)
                        case Inr{later}:
                          match later:
                            case Inl{same}: Helper.not_id(1n,6n,{==},same)
                            case Inr{later}:
                              later

def absent2(member: Lists.Member(Context.DeclId,Context.DeclId{2n},[Context.DeclId{3n},Context.DeclId{4n},Context.DeclId{7n},Context.DeclId{5n},Context.DeclId{8n},Context.DeclId{6n}])) -> Empty:
  match member:
    case Inl{same}: Helper.not_id(2n,3n,{==},same)
    case Inr{later}:
      match later:
        case Inl{same}: Helper.not_id(2n,4n,{==},same)
        case Inr{later}:
          match later:
            case Inl{same}: Helper.not_id(2n,7n,{==},same)
            case Inr{later}:
              match later:
                case Inl{same}: Helper.not_id(2n,5n,{==},same)
                case Inr{later}:
                  match later:
                    case Inl{same}: Helper.not_id(2n,8n,{==},same)
                    case Inr{later}:
                      match later:
                        case Inl{same}: Helper.not_id(2n,6n,{==},same)
                        case Inr{later}:
                          later

def absent3(member: Lists.Member(Context.DeclId,Context.DeclId{3n},[Context.DeclId{4n},Context.DeclId{7n},Context.DeclId{5n},Context.DeclId{8n},Context.DeclId{6n}])) -> Empty:
  match member:
    case Inl{same}: Helper.not_id(3n,4n,{==},same)
    case Inr{later}:
      match later:
        case Inl{same}: Helper.not_id(3n,7n,{==},same)
        case Inr{later}:
          match later:
            case Inl{same}: Helper.not_id(3n,5n,{==},same)
            case Inr{later}:
              match later:
                case Inl{same}: Helper.not_id(3n,8n,{==},same)
                case Inr{later}:
                  match later:
                    case Inl{same}: Helper.not_id(3n,6n,{==},same)
                    case Inr{later}:
                      later

def absent4(member: Lists.Member(Context.DeclId,Context.DeclId{4n},[Context.DeclId{7n},Context.DeclId{5n},Context.DeclId{8n},Context.DeclId{6n}])) -> Empty:
  match member:
    case Inl{same}: Helper.not_id(4n,7n,{==},same)
    case Inr{later}:
      match later:
        case Inl{same}: Helper.not_id(4n,5n,{==},same)
        case Inr{later}:
          match later:
            case Inl{same}: Helper.not_id(4n,8n,{==},same)
            case Inr{later}:
              match later:
                case Inl{same}: Helper.not_id(4n,6n,{==},same)
                case Inr{later}:
                  later

def absent5(member: Lists.Member(Context.DeclId,Context.DeclId{7n},[Context.DeclId{5n},Context.DeclId{8n},Context.DeclId{6n}])) -> Empty:
  match member:
    case Inl{same}: Helper.not_id(7n,5n,{==},same)
    case Inr{later}:
      match later:
        case Inl{same}: Helper.not_id(7n,8n,{==},same)
        case Inr{later}:
          match later:
            case Inl{same}: Helper.not_id(7n,6n,{==},same)
            case Inr{later}:
              later

def absent6(member: Lists.Member(Context.DeclId,Context.DeclId{5n},[Context.DeclId{8n},Context.DeclId{6n}])) -> Empty:
  match member:
    case Inl{same}: Helper.not_id(5n,8n,{==},same)
    case Inr{later}:
      match later:
        case Inl{same}: Helper.not_id(5n,6n,{==},same)
        case Inr{later}:
          later

def absent7(member: Lists.Member(Context.DeclId,Context.DeclId{8n},[Context.DeclId{6n}])) -> Empty:
  match member:
    case Inl{same}: Helper.not_id(8n,6n,{==},same)
    case Inr{later}:
      later

def absent8(member: Lists.Member(Context.DeclId,Context.DeclId{6n},[])) -> Empty:
  member

# [proof->req~clafer-input-wellformedness~1]
def unique() -> Lists.Nodup(Context.DeclId,Occurrence.ids(Traversal.ast_entries(Source.original()))):
  (absent0,(absent1,(absent2,(absent3,(absent4,(absent5,(absent6,(absent7,(absent8,Unit{})))))))))
