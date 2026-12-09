import Base
import ./SourceFixture.bend as Source
import ./Occurrence.bend as Occurrence
import ./ProofHelpers.bend as Helper
import ./Positions.bend as Positions
import ./Facts.bend as Facts
import ./Rank.bend as Rank
import ./WellFormed.bend as Input
import ../syntax/Context.bend as Context
import ../syntax/Data.bend as Syntax
import ../syntax/Defaults.bend as Defaults
import ../syntax/Kinds.bend as Kinds
import ../syntax/Lists.bend as Lists
import ../syntax/Resolution.bend as Resolution
import ../syntax/Traversal.bend as Traversal
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/multiplicity/Finite.bend as Finite
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../FormalCD/structure/Name.bend as Name

def RootShape(+i: Occurrence.At(Source.original())) -> Type:
  {Occurrence.parent(Source.original(),i) == None{} : Maybe<&2,Context.DeclId>} &
  ({Syntax.reference(Occurrence.declaration(Source.original(),i)) == Syntax.BasicReference{} : Syntax.Reference} &
   ({Syntax.super(Occurrence.declaration(Source.original(),i)) == None{} : Maybe<&2,Context.DeclId>} & {Syntax.abstract(Occurrence.declaration(Source.original(),i)) == False{} : Bool}))

def PrimitiveShape(+i: Occurrence.At(Source.original()),+domain: Syntax.PrimitiveDomain) -> Type:
  {Occurrence.parent(Source.original(),i) == Some{Traversal.ast_root(Source.original())} : Maybe<&2,Context.DeclId>} &
  ({Syntax.reference(Occurrence.declaration(Source.original(),i)) == Syntax.BasicReference{} : Syntax.Reference} &
   ({Syntax.super(Occurrence.declaration(Source.original(),i)) == None{} : Maybe<&2,Context.DeclId>} & Name.Same(Syntax.name(Occurrence.declaration(Source.original(),i)),Syntax.primitive_name(domain))))

def root_exists() -> Occurrence.Known(Source.original(),Traversal.ast_root(Source.original())):
  (Positions.i0(),{==})

def root_origin(+i: Occurrence.At(Source.original())) -> ({Syntax.origin(Occurrence.declaration(Source.original(),i)) == Syntax.SyntheticRoot{} : Syntax.Origin} -> {Occurrence.id(Source.original(),i) == Traversal.ast_root(Source.original()) : Context.DeclId}) &
    ({Occurrence.id(Source.original(),i) == Traversal.ast_root(Source.original()) : Context.DeclId} -> {Syntax.origin(Occurrence.declaration(Source.original(),i)) == Syntax.SyntheticRoot{} : Syntax.Origin}):
  match i:
    case Index.ZeroIndex{}:
      (same => {==},same => {==})
    case Index.NextIndex{ir}:
      match ir:
        case Index.ZeroIndex{}:
          (same => Index.absurd({Occurrence.id(Source.original(),i) == Traversal.ast_root(Source.original()) : Context.DeclId},Helper.not_root(Syntax.origin(Occurrence.declaration(Source.original(),i)),{==},same)),same => Index.absurd({Syntax.origin(Occurrence.declaration(Source.original(),i)) == Syntax.SyntheticRoot{} : Syntax.Origin},Helper.not_id(1n,0n,{==},same)))
        case Index.NextIndex{irr}:
          match irr:
            case Index.ZeroIndex{}:
              (same => Index.absurd({Occurrence.id(Source.original(),i) == Traversal.ast_root(Source.original()) : Context.DeclId},Helper.not_root(Syntax.origin(Occurrence.declaration(Source.original(),i)),{==},same)),same => Index.absurd({Syntax.origin(Occurrence.declaration(Source.original(),i)) == Syntax.SyntheticRoot{} : Syntax.Origin},Helper.not_id(2n,0n,{==},same)))
            case Index.NextIndex{irrr}:
              match irrr:
                case Index.ZeroIndex{}:
                  (same => Index.absurd({Occurrence.id(Source.original(),i) == Traversal.ast_root(Source.original()) : Context.DeclId},Helper.not_root(Syntax.origin(Occurrence.declaration(Source.original(),i)),{==},same)),same => Index.absurd({Syntax.origin(Occurrence.declaration(Source.original(),i)) == Syntax.SyntheticRoot{} : Syntax.Origin},Helper.not_id(3n,0n,{==},same)))
                case Index.NextIndex{irrrr}:
                  match irrrr:
                    case Index.ZeroIndex{}:
                      (same => Index.absurd({Occurrence.id(Source.original(),i) == Traversal.ast_root(Source.original()) : Context.DeclId},Helper.not_root(Syntax.origin(Occurrence.declaration(Source.original(),i)),{==},same)),same => Index.absurd({Syntax.origin(Occurrence.declaration(Source.original(),i)) == Syntax.SyntheticRoot{} : Syntax.Origin},Helper.not_id(4n,0n,{==},same)))
                    case Index.NextIndex{irrrrr}:
                      match irrrrr:
                        case Index.ZeroIndex{}:
                          (same => Index.absurd({Occurrence.id(Source.original(),i) == Traversal.ast_root(Source.original()) : Context.DeclId},Helper.not_root(Syntax.origin(Occurrence.declaration(Source.original(),i)),{==},same)),same => Index.absurd({Syntax.origin(Occurrence.declaration(Source.original(),i)) == Syntax.SyntheticRoot{} : Syntax.Origin},Helper.not_id(7n,0n,{==},same)))
                        case Index.NextIndex{irrrrrr}:
                          match irrrrrr:
                            case Index.ZeroIndex{}:
                              (same => Index.absurd({Occurrence.id(Source.original(),i) == Traversal.ast_root(Source.original()) : Context.DeclId},Helper.not_root(Syntax.origin(Occurrence.declaration(Source.original(),i)),{==},same)),same => Index.absurd({Syntax.origin(Occurrence.declaration(Source.original(),i)) == Syntax.SyntheticRoot{} : Syntax.Origin},Helper.not_id(5n,0n,{==},same)))
                            case Index.NextIndex{irrrrrrr}:
                              match irrrrrrr:
                                case Index.ZeroIndex{}:
                                  (same => Index.absurd({Occurrence.id(Source.original(),i) == Traversal.ast_root(Source.original()) : Context.DeclId},Helper.not_root(Syntax.origin(Occurrence.declaration(Source.original(),i)),{==},same)),same => Index.absurd({Syntax.origin(Occurrence.declaration(Source.original(),i)) == Syntax.SyntheticRoot{} : Syntax.Origin},Helper.not_id(8n,0n,{==},same)))
                                case Index.NextIndex{irrrrrrrr}:
                                  match irrrrrrrr:
                                    case Index.ZeroIndex{}:
                                      (same => Index.absurd({Occurrence.id(Source.original(),i) == Traversal.ast_root(Source.original()) : Context.DeclId},Helper.not_root(Syntax.origin(Occurrence.declaration(Source.original(),i)),{==},same)),same => Index.absurd({Syntax.origin(Occurrence.declaration(Source.original(),i)) == Syntax.SyntheticRoot{} : Syntax.Origin},Helper.not_id(6n,0n,{==},same)))
                                    case Index.NextIndex{irrrrrrrrr}:
                                      match irrrrrrrrr:

def root_shape(+i: Occurrence.At(Source.original()),same: {Occurrence.id(Source.original(),i) == Traversal.ast_root(Source.original()) : Context.DeclId}) -> RootShape(i):
  match i:
    case Index.ZeroIndex{}:
      ({==},({==},({==},{==})))
    case Index.NextIndex{ir}:
      match ir:
        case Index.ZeroIndex{}:
          Index.absurd(RootShape(i),Helper.not_id(1n,0n,{==},same))
        case Index.NextIndex{irr}:
          match irr:
            case Index.ZeroIndex{}:
              Index.absurd(RootShape(i),Helper.not_id(2n,0n,{==},same))
            case Index.NextIndex{irrr}:
              match irrr:
                case Index.ZeroIndex{}:
                  Index.absurd(RootShape(i),Helper.not_id(3n,0n,{==},same))
                case Index.NextIndex{irrrr}:
                  match irrrr:
                    case Index.ZeroIndex{}:
                      Index.absurd(RootShape(i),Helper.not_id(4n,0n,{==},same))
                    case Index.NextIndex{irrrrr}:
                      match irrrrr:
                        case Index.ZeroIndex{}:
                          Index.absurd(RootShape(i),Helper.not_id(7n,0n,{==},same))
                        case Index.NextIndex{irrrrrr}:
                          match irrrrrr:
                            case Index.ZeroIndex{}:
                              Index.absurd(RootShape(i),Helper.not_id(5n,0n,{==},same))
                            case Index.NextIndex{irrrrrrr}:
                              match irrrrrrr:
                                case Index.ZeroIndex{}:
                                  Index.absurd(RootShape(i),Helper.not_id(8n,0n,{==},same))
                                case Index.NextIndex{irrrrrrrr}:
                                  match irrrrrrrr:
                                    case Index.ZeroIndex{}:
                                      Index.absurd(RootShape(i),Helper.not_id(6n,0n,{==},same))
                                    case Index.NextIndex{irrrrrrrrr}:
                                      match irrrrrrrrr:

def parent_exists(+i: Occurrence.At(Source.original()),+p: Context.DeclId,same: {Occurrence.parent(Source.original(),i) == Some{p} : Maybe<&2,Context.DeclId>}) -> Occurrence.Known(Source.original(),p):
  match i:
    case Index.ZeroIndex{}:
      Index.absurd(Occurrence.Known(Source.original(),p),Helper.none_some(Context.DeclId,p,same))
    case Index.NextIndex{ir}:
      match ir:
        case Index.ZeroIndex{}:
          (Positions.i0(),Helper.some_id(Context.DeclId{0n},p,same))
        case Index.NextIndex{irr}:
          match irr:
            case Index.ZeroIndex{}:
              (Positions.i0(),Helper.some_id(Context.DeclId{0n},p,same))
            case Index.NextIndex{irrr}:
              match irrr:
                case Index.ZeroIndex{}:
                  (Positions.i0(),Helper.some_id(Context.DeclId{0n},p,same))
                case Index.NextIndex{irrrr}:
                  match irrrr:
                    case Index.ZeroIndex{}:
                      (Positions.i0(),Helper.some_id(Context.DeclId{0n},p,same))
                    case Index.NextIndex{irrrrr}:
                      match irrrrr:
                        case Index.ZeroIndex{}:
                          (Positions.i0(),Helper.some_id(Context.DeclId{0n},p,same))
                        case Index.NextIndex{irrrrrr}:
                          match irrrrrr:
                            case Index.ZeroIndex{}:
                              Index.absurd(Occurrence.Known(Source.original(),p),Helper.none_some(Context.DeclId,p,same))
                            case Index.NextIndex{irrrrrrr}:
                              match irrrrrrr:
                                case Index.ZeroIndex{}:
                                  (Positions.i6(),Helper.some_id(Context.DeclId{5n},p,same))
                                case Index.NextIndex{irrrrrrrr}:
                                  match irrrrrrrr:
                                    case Index.ZeroIndex{}:
                                      Index.absurd(Occurrence.Known(Source.original(),p),Helper.none_some(Context.DeclId,p,same))
                                    case Index.NextIndex{irrrrrrrrr}:
                                      match irrrrrrrrr:

def parentless(+i: Occurrence.At(Source.original()),same: {Occurrence.parent(Source.original(),i) == None{} : Maybe<&2,Context.DeclId>},different: ({Occurrence.id(Source.original(),i) == Traversal.ast_root(Source.original()) : Context.DeclId} -> Empty)) -> {Syntax.abstract(Occurrence.declaration(Source.original(),i)) == True{} : Bool}:
  match i:
    case Index.ZeroIndex{}:
      Index.absurd({Syntax.abstract(Occurrence.declaration(Source.original(),i)) == True{} : Bool},different({==}))
    case Index.NextIndex{ir}:
      match ir:
        case Index.ZeroIndex{}:
          Index.absurd({Syntax.abstract(Occurrence.declaration(Source.original(),i)) == True{} : Bool},Helper.some_none(Context.DeclId,Context.DeclId{0n},same))
        case Index.NextIndex{irr}:
          match irr:
            case Index.ZeroIndex{}:
              Index.absurd({Syntax.abstract(Occurrence.declaration(Source.original(),i)) == True{} : Bool},Helper.some_none(Context.DeclId,Context.DeclId{0n},same))
            case Index.NextIndex{irrr}:
              match irrr:
                case Index.ZeroIndex{}:
                  Index.absurd({Syntax.abstract(Occurrence.declaration(Source.original(),i)) == True{} : Bool},Helper.some_none(Context.DeclId,Context.DeclId{0n},same))
                case Index.NextIndex{irrrr}:
                  match irrrr:
                    case Index.ZeroIndex{}:
                      Index.absurd({Syntax.abstract(Occurrence.declaration(Source.original(),i)) == True{} : Bool},Helper.some_none(Context.DeclId,Context.DeclId{0n},same))
                    case Index.NextIndex{irrrrr}:
                      match irrrrr:
                        case Index.ZeroIndex{}:
                          Index.absurd({Syntax.abstract(Occurrence.declaration(Source.original(),i)) == True{} : Bool},Helper.some_none(Context.DeclId,Context.DeclId{0n},same))
                        case Index.NextIndex{irrrrrr}:
                          match irrrrrr:
                            case Index.ZeroIndex{}:
                              {==}
                            case Index.NextIndex{irrrrrrr}:
                              match irrrrrrr:
                                case Index.ZeroIndex{}:
                                  Index.absurd({Syntax.abstract(Occurrence.declaration(Source.original(),i)) == True{} : Bool},Helper.some_none(Context.DeclId,Context.DeclId{5n},same))
                                case Index.NextIndex{irrrrrrrr}:
                                  match irrrrrrrr:
                                    case Index.ZeroIndex{}:
                                      {==}
                                    case Index.NextIndex{irrrrrrrrr}:
                                      match irrrrrrrrr:

def nested(+d: Occurrence.At(Source.original()),+p: Occurrence.At(Source.original()),edge: Occurrence.Parent(Source.original(),p,d),abstract: {Syntax.abstract(Occurrence.declaration(Source.original(),d)) == True{} : Bool}) -> {Syntax.abstract(Occurrence.declaration(Source.original(),p)) == True{} : Bool}:
  match d:
    case Index.ZeroIndex{}:
      Index.absurd({Syntax.abstract(Occurrence.declaration(Source.original(),p)) == True{} : Bool},Logic.false_true(abstract))
    case Index.NextIndex{dr}:
      match dr:
        case Index.ZeroIndex{}:
          Index.absurd({Syntax.abstract(Occurrence.declaration(Source.original(),p)) == True{} : Bool},Logic.false_true(abstract))
        case Index.NextIndex{drr}:
          match drr:
            case Index.ZeroIndex{}:
              Index.absurd({Syntax.abstract(Occurrence.declaration(Source.original(),p)) == True{} : Bool},Logic.false_true(abstract))
            case Index.NextIndex{drrr}:
              match drrr:
                case Index.ZeroIndex{}:
                  Index.absurd({Syntax.abstract(Occurrence.declaration(Source.original(),p)) == True{} : Bool},Logic.false_true(abstract))
                case Index.NextIndex{drrrr}:
                  match drrrr:
                    case Index.ZeroIndex{}:
                      Index.absurd({Syntax.abstract(Occurrence.declaration(Source.original(),p)) == True{} : Bool},Logic.false_true(abstract))
                    case Index.NextIndex{drrrrr}:
                      match drrrrr:
                        case Index.ZeroIndex{}:
                          Index.absurd({Syntax.abstract(Occurrence.declaration(Source.original(),p)) == True{} : Bool},Logic.false_true(abstract))
                        case Index.NextIndex{drrrrrr}:
                          match drrrrrr:
                            case Index.ZeroIndex{}:
                              Index.absurd({Syntax.abstract(Occurrence.declaration(Source.original(),p)) == True{} : Bool},Helper.none_some(Context.DeclId,Occurrence.id(Source.original(),p),edge))
                            case Index.NextIndex{drrrrrrr}:
                              match drrrrrrr:
                                case Index.ZeroIndex{}:
                                  match p:
                                    case Index.ZeroIndex{}:
                                      Index.absurd({Syntax.abstract(Occurrence.declaration(Source.original(),p)) == True{} : Bool},Helper.not_some_id(5n,0n,{==},edge))
                                    case Index.NextIndex{pr}:
                                      match pr:
                                        case Index.ZeroIndex{}:
                                          Index.absurd({Syntax.abstract(Occurrence.declaration(Source.original(),p)) == True{} : Bool},Helper.not_some_id(5n,1n,{==},edge))
                                        case Index.NextIndex{prr}:
                                          match prr:
                                            case Index.ZeroIndex{}:
                                              Index.absurd({Syntax.abstract(Occurrence.declaration(Source.original(),p)) == True{} : Bool},Helper.not_some_id(5n,2n,{==},edge))
                                            case Index.NextIndex{prrr}:
                                              match prrr:
                                                case Index.ZeroIndex{}:
                                                  Index.absurd({Syntax.abstract(Occurrence.declaration(Source.original(),p)) == True{} : Bool},Helper.not_some_id(5n,3n,{==},edge))
                                                case Index.NextIndex{prrrr}:
                                                  match prrrr:
                                                    case Index.ZeroIndex{}:
                                                      Index.absurd({Syntax.abstract(Occurrence.declaration(Source.original(),p)) == True{} : Bool},Helper.not_some_id(5n,4n,{==},edge))
                                                    case Index.NextIndex{prrrrr}:
                                                      match prrrrr:
                                                        case Index.ZeroIndex{}:
                                                          Index.absurd({Syntax.abstract(Occurrence.declaration(Source.original(),p)) == True{} : Bool},Helper.not_some_id(5n,7n,{==},edge))
                                                        case Index.NextIndex{prrrrrr}:
                                                          match prrrrrr:
                                                            case Index.ZeroIndex{}:
                                                              {==}
                                                            case Index.NextIndex{prrrrrrr}:
                                                              match prrrrrrr:
                                                                case Index.ZeroIndex{}:
                                                                  Index.absurd({Syntax.abstract(Occurrence.declaration(Source.original(),p)) == True{} : Bool},Helper.not_some_id(5n,8n,{==},edge))
                                                                case Index.NextIndex{prrrrrrrr}:
                                                                  match prrrrrrrr:
                                                                    case Index.ZeroIndex{}:
                                                                      Index.absurd({Syntax.abstract(Occurrence.declaration(Source.original(),p)) == True{} : Bool},Helper.not_some_id(5n,6n,{==},edge))
                                                                    case Index.NextIndex{prrrrrrrrr}:
                                                                      match prrrrrrrrr:
                                case Index.NextIndex{drrrrrrrr}:
                                  match drrrrrrrr:
                                    case Index.ZeroIndex{}:
                                      Index.absurd({Syntax.abstract(Occurrence.declaration(Source.original(),p)) == True{} : Bool},Helper.none_some(Context.DeclId,Occurrence.id(Source.original(),p),edge))
                                    case Index.NextIndex{drrrrrrrrr}:
                                      match drrrrrrrrr:

def primitive_shape(+i: Occurrence.At(Source.original()),+domain: Syntax.PrimitiveDomain,same: {Syntax.origin(Occurrence.declaration(Source.original(),i)) == Syntax.Primitive{domain} : Syntax.Origin}) -> PrimitiveShape(i,domain):
  match i:
    case Index.ZeroIndex{}:
      Index.absurd(PrimitiveShape(i,domain),Helper.not_primitive(Syntax.origin(Occurrence.declaration(Source.original(),i)),domain,{==},same))
    case Index.NextIndex{ir}:
      match ir:
        case Index.ZeroIndex{}:
          ({==},({==},({==},Helper.primitive_name(domain,same))))
        case Index.NextIndex{irr}:
          match irr:
            case Index.ZeroIndex{}:
              Index.absurd(PrimitiveShape(i,domain),Helper.not_primitive(Syntax.origin(Occurrence.declaration(Source.original(),i)),domain,{==},same))
            case Index.NextIndex{irrr}:
              match irrr:
                case Index.ZeroIndex{}:
                  Index.absurd(PrimitiveShape(i,domain),Helper.not_primitive(Syntax.origin(Occurrence.declaration(Source.original(),i)),domain,{==},same))
                case Index.NextIndex{irrrr}:
                  match irrrr:
                    case Index.ZeroIndex{}:
                      Index.absurd(PrimitiveShape(i,domain),Helper.not_primitive(Syntax.origin(Occurrence.declaration(Source.original(),i)),domain,{==},same))
                    case Index.NextIndex{irrrrr}:
                      match irrrrr:
                        case Index.ZeroIndex{}:
                          Index.absurd(PrimitiveShape(i,domain),Helper.not_primitive(Syntax.origin(Occurrence.declaration(Source.original(),i)),domain,{==},same))
                        case Index.NextIndex{irrrrrr}:
                          match irrrrrr:
                            case Index.ZeroIndex{}:
                              Index.absurd(PrimitiveShape(i,domain),Helper.not_primitive(Syntax.origin(Occurrence.declaration(Source.original(),i)),domain,{==},same))
                            case Index.NextIndex{irrrrrrr}:
                              match irrrrrrr:
                                case Index.ZeroIndex{}:
                                  Index.absurd(PrimitiveShape(i,domain),Helper.not_primitive(Syntax.origin(Occurrence.declaration(Source.original(),i)),domain,{==},same))
                                case Index.NextIndex{irrrrrrrr}:
                                  match irrrrrrrr:
                                    case Index.ZeroIndex{}:
                                      Index.absurd(PrimitiveShape(i,domain),Helper.not_primitive(Syntax.origin(Occurrence.declaration(Source.original(),i)),domain,{==},same))
                                    case Index.NextIndex{irrrrrrrrr}:
                                      match irrrrrrrrr:

def unique_domains(+i: Occurrence.At(Source.original()),+j: Occurrence.At(Source.original()),+domain: Syntax.PrimitiveDomain,first: {Syntax.origin(Occurrence.declaration(Source.original(),i)) == Syntax.Primitive{domain} : Syntax.Origin},second: {Syntax.origin(Occurrence.declaration(Source.original(),j)) == Syntax.Primitive{domain} : Syntax.Origin}) -> {Occurrence.entry(Source.original(),i) == Occurrence.entry(Source.original(),j) : Traversal.Located}:
  match i:
    case Index.ZeroIndex{}:
      Index.absurd({Occurrence.entry(Source.original(),i) == Occurrence.entry(Source.original(),j) : Traversal.Located},Helper.not_primitive(Syntax.origin(Occurrence.declaration(Source.original(),i)),domain,{==},first))
    case Index.NextIndex{ir}:
      match ir:
        case Index.ZeroIndex{}:
          match j:
            case Index.ZeroIndex{}:
              Index.absurd({Occurrence.entry(Source.original(),i) == Occurrence.entry(Source.original(),j) : Traversal.Located},Helper.not_primitive(Syntax.origin(Occurrence.declaration(Source.original(),j)),domain,{==},second))
            case Index.NextIndex{jr}:
              match jr:
                case Index.ZeroIndex{}:
                  {==}
                case Index.NextIndex{jrr}:
                  match jrr:
                    case Index.ZeroIndex{}:
                      Index.absurd({Occurrence.entry(Source.original(),i) == Occurrence.entry(Source.original(),j) : Traversal.Located},Helper.not_primitive(Syntax.origin(Occurrence.declaration(Source.original(),j)),domain,{==},second))
                    case Index.NextIndex{jrrr}:
                      match jrrr:
                        case Index.ZeroIndex{}:
                          Index.absurd({Occurrence.entry(Source.original(),i) == Occurrence.entry(Source.original(),j) : Traversal.Located},Helper.not_primitive(Syntax.origin(Occurrence.declaration(Source.original(),j)),domain,{==},second))
                        case Index.NextIndex{jrrrr}:
                          match jrrrr:
                            case Index.ZeroIndex{}:
                              Index.absurd({Occurrence.entry(Source.original(),i) == Occurrence.entry(Source.original(),j) : Traversal.Located},Helper.not_primitive(Syntax.origin(Occurrence.declaration(Source.original(),j)),domain,{==},second))
                            case Index.NextIndex{jrrrrr}:
                              match jrrrrr:
                                case Index.ZeroIndex{}:
                                  Index.absurd({Occurrence.entry(Source.original(),i) == Occurrence.entry(Source.original(),j) : Traversal.Located},Helper.not_primitive(Syntax.origin(Occurrence.declaration(Source.original(),j)),domain,{==},second))
                                case Index.NextIndex{jrrrrrr}:
                                  match jrrrrrr:
                                    case Index.ZeroIndex{}:
                                      Index.absurd({Occurrence.entry(Source.original(),i) == Occurrence.entry(Source.original(),j) : Traversal.Located},Helper.not_primitive(Syntax.origin(Occurrence.declaration(Source.original(),j)),domain,{==},second))
                                    case Index.NextIndex{jrrrrrrr}:
                                      match jrrrrrrr:
                                        case Index.ZeroIndex{}:
                                          Index.absurd({Occurrence.entry(Source.original(),i) == Occurrence.entry(Source.original(),j) : Traversal.Located},Helper.not_primitive(Syntax.origin(Occurrence.declaration(Source.original(),j)),domain,{==},second))
                                        case Index.NextIndex{jrrrrrrrr}:
                                          match jrrrrrrrr:
                                            case Index.ZeroIndex{}:
                                              Index.absurd({Occurrence.entry(Source.original(),i) == Occurrence.entry(Source.original(),j) : Traversal.Located},Helper.not_primitive(Syntax.origin(Occurrence.declaration(Source.original(),j)),domain,{==},second))
                                            case Index.NextIndex{jrrrrrrrrr}:
                                              match jrrrrrrrrr:
        case Index.NextIndex{irr}:
          match irr:
            case Index.ZeroIndex{}:
              Index.absurd({Occurrence.entry(Source.original(),i) == Occurrence.entry(Source.original(),j) : Traversal.Located},Helper.not_primitive(Syntax.origin(Occurrence.declaration(Source.original(),i)),domain,{==},first))
            case Index.NextIndex{irrr}:
              match irrr:
                case Index.ZeroIndex{}:
                  Index.absurd({Occurrence.entry(Source.original(),i) == Occurrence.entry(Source.original(),j) : Traversal.Located},Helper.not_primitive(Syntax.origin(Occurrence.declaration(Source.original(),i)),domain,{==},first))
                case Index.NextIndex{irrrr}:
                  match irrrr:
                    case Index.ZeroIndex{}:
                      Index.absurd({Occurrence.entry(Source.original(),i) == Occurrence.entry(Source.original(),j) : Traversal.Located},Helper.not_primitive(Syntax.origin(Occurrence.declaration(Source.original(),i)),domain,{==},first))
                    case Index.NextIndex{irrrrr}:
                      match irrrrr:
                        case Index.ZeroIndex{}:
                          Index.absurd({Occurrence.entry(Source.original(),i) == Occurrence.entry(Source.original(),j) : Traversal.Located},Helper.not_primitive(Syntax.origin(Occurrence.declaration(Source.original(),i)),domain,{==},first))
                        case Index.NextIndex{irrrrrr}:
                          match irrrrrr:
                            case Index.ZeroIndex{}:
                              Index.absurd({Occurrence.entry(Source.original(),i) == Occurrence.entry(Source.original(),j) : Traversal.Located},Helper.not_primitive(Syntax.origin(Occurrence.declaration(Source.original(),i)),domain,{==},first))
                            case Index.NextIndex{irrrrrrr}:
                              match irrrrrrr:
                                case Index.ZeroIndex{}:
                                  Index.absurd({Occurrence.entry(Source.original(),i) == Occurrence.entry(Source.original(),j) : Traversal.Located},Helper.not_primitive(Syntax.origin(Occurrence.declaration(Source.original(),i)),domain,{==},first))
                                case Index.NextIndex{irrrrrrrr}:
                                  match irrrrrrrr:
                                    case Index.ZeroIndex{}:
                                      Index.absurd({Occurrence.entry(Source.original(),i) == Occurrence.entry(Source.original(),j) : Traversal.Located},Helper.not_primitive(Syntax.origin(Occurrence.declaration(Source.original(),i)),domain,{==},first))
                                    case Index.NextIndex{irrrrrrrrr}:
                                      match irrrrrrrrr:

def targets(+i: Occurrence.At(Source.original()),+t: Context.DeclId,same: {Syntax.target(Syntax.reference(Occurrence.declaration(Source.original(),i))) == Some{t} : Maybe<&2,Context.DeclId>}) -> Occurrence.Known(Source.original(),t):
  match i:
    case Index.ZeroIndex{}:
      Index.absurd(Occurrence.Known(Source.original(),t),Helper.none_some(Context.DeclId,t,same))
    case Index.NextIndex{ir}:
      match ir:
        case Index.ZeroIndex{}:
          Index.absurd(Occurrence.Known(Source.original(),t),Helper.none_some(Context.DeclId,t,same))
        case Index.NextIndex{irr}:
          match irr:
            case Index.ZeroIndex{}:
              Index.absurd(Occurrence.Known(Source.original(),t),Helper.none_some(Context.DeclId,t,same))
            case Index.NextIndex{irrr}:
              match irrr:
                case Index.ZeroIndex{}:
                  (Positions.i4(),Helper.some_id(Context.DeclId{4n},t,same))
                case Index.NextIndex{irrrr}:
                  match irrrr:
                    case Index.ZeroIndex{}:
                      (Positions.i3(),Helper.some_id(Context.DeclId{3n},t,same))
                    case Index.NextIndex{irrrrr}:
                      match irrrrr:
                        case Index.ZeroIndex{}:
                          (Positions.i2(),Helper.some_id(Context.DeclId{2n},t,same))
                        case Index.NextIndex{irrrrrr}:
                          match irrrrrr:
                            case Index.ZeroIndex{}:
                              Index.absurd(Occurrence.Known(Source.original(),t),Helper.none_some(Context.DeclId,t,same))
                            case Index.NextIndex{irrrrrrr}:
                              match irrrrrrr:
                                case Index.ZeroIndex{}:
                                  Index.absurd(Occurrence.Known(Source.original(),t),Helper.none_some(Context.DeclId,t,same))
                                case Index.NextIndex{irrrrrrrr}:
                                  match irrrrrrrr:
                                    case Index.ZeroIndex{}:
                                      (Positions.i2(),Helper.some_id(Context.DeclId{2n},t,same))
                                    case Index.NextIndex{irrrrrrrrr}:
                                      match irrrrrrrrr:

def supers(+i: Occurrence.At(Source.original()),+t: Context.DeclId,same: {Syntax.super(Occurrence.declaration(Source.original(),i)) == Some{t} : Maybe<&2,Context.DeclId>}) -> Occurrence.Known(Source.original(),t):
  match i:
    case Index.ZeroIndex{}:
      Index.absurd(Occurrence.Known(Source.original(),t),Helper.none_some(Context.DeclId,t,same))
    case Index.NextIndex{ir}:
      match ir:
        case Index.ZeroIndex{}:
          Index.absurd(Occurrence.Known(Source.original(),t),Helper.none_some(Context.DeclId,t,same))
        case Index.NextIndex{irr}:
          match irr:
            case Index.ZeroIndex{}:
              Index.absurd(Occurrence.Known(Source.original(),t),Helper.none_some(Context.DeclId,t,same))
            case Index.NextIndex{irrr}:
              match irrr:
                case Index.ZeroIndex{}:
                  Index.absurd(Occurrence.Known(Source.original(),t),Helper.none_some(Context.DeclId,t,same))
                case Index.NextIndex{irrrr}:
                  match irrrr:
                    case Index.ZeroIndex{}:
                      Index.absurd(Occurrence.Known(Source.original(),t),Helper.none_some(Context.DeclId,t,same))
                    case Index.NextIndex{irrrrr}:
                      match irrrrr:
                        case Index.ZeroIndex{}:
                          (Positions.i8(),Helper.some_id(Context.DeclId{6n},t,same))
                        case Index.NextIndex{irrrrrr}:
                          match irrrrrr:
                            case Index.ZeroIndex{}:
                              Index.absurd(Occurrence.Known(Source.original(),t),Helper.none_some(Context.DeclId,t,same))
                            case Index.NextIndex{irrrrrrr}:
                              match irrrrrrr:
                                case Index.ZeroIndex{}:
                                  Index.absurd(Occurrence.Known(Source.original(),t),Helper.none_some(Context.DeclId,t,same))
                                case Index.NextIndex{irrrrrrrr}:
                                  match irrrrrrrr:
                                    case Index.ZeroIndex{}:
                                      Index.absurd(Occurrence.Known(Source.original(),t),Helper.none_some(Context.DeclId,t,same))
                                    case Index.NextIndex{irrrrrrrrr}:
                                      match irrrrrrrrr:

def kind(+d: Occurrence.At(Source.original()),+s: Occurrence.At(Source.original()),edge: Occurrence.Super(Source.original(),s,d)) -> Kinds.CanExtend(Syntax.kind(Syntax.reference(Occurrence.declaration(Source.original(),d))),Syntax.kind(Syntax.reference(Occurrence.declaration(Source.original(),s)))):
  match d:
    case Index.ZeroIndex{}:
      Index.absurd(Kinds.CanExtend(Syntax.kind(Syntax.reference(Occurrence.declaration(Source.original(),d))),Syntax.kind(Syntax.reference(Occurrence.declaration(Source.original(),s)))),Helper.none_some(Context.DeclId,Occurrence.id(Source.original(),s),edge))
    case Index.NextIndex{dr}:
      match dr:
        case Index.ZeroIndex{}:
          Index.absurd(Kinds.CanExtend(Syntax.kind(Syntax.reference(Occurrence.declaration(Source.original(),d))),Syntax.kind(Syntax.reference(Occurrence.declaration(Source.original(),s)))),Helper.none_some(Context.DeclId,Occurrence.id(Source.original(),s),edge))
        case Index.NextIndex{drr}:
          match drr:
            case Index.ZeroIndex{}:
              Index.absurd(Kinds.CanExtend(Syntax.kind(Syntax.reference(Occurrence.declaration(Source.original(),d))),Syntax.kind(Syntax.reference(Occurrence.declaration(Source.original(),s)))),Helper.none_some(Context.DeclId,Occurrence.id(Source.original(),s),edge))
            case Index.NextIndex{drrr}:
              match drrr:
                case Index.ZeroIndex{}:
                  Index.absurd(Kinds.CanExtend(Syntax.kind(Syntax.reference(Occurrence.declaration(Source.original(),d))),Syntax.kind(Syntax.reference(Occurrence.declaration(Source.original(),s)))),Helper.none_some(Context.DeclId,Occurrence.id(Source.original(),s),edge))
                case Index.NextIndex{drrrr}:
                  match drrrr:
                    case Index.ZeroIndex{}:
                      Index.absurd(Kinds.CanExtend(Syntax.kind(Syntax.reference(Occurrence.declaration(Source.original(),d))),Syntax.kind(Syntax.reference(Occurrence.declaration(Source.original(),s)))),Helper.none_some(Context.DeclId,Occurrence.id(Source.original(),s),edge))
                    case Index.NextIndex{drrrrr}:
                      match drrrrr:
                        case Index.ZeroIndex{}:
                          match s:
                            case Index.ZeroIndex{}:
                              Index.absurd(Kinds.CanExtend(Syntax.kind(Syntax.reference(Occurrence.declaration(Source.original(),d))),Syntax.kind(Syntax.reference(Occurrence.declaration(Source.original(),s)))),Helper.not_some_id(6n,0n,{==},edge))
                            case Index.NextIndex{sr}:
                              match sr:
                                case Index.ZeroIndex{}:
                                  Index.absurd(Kinds.CanExtend(Syntax.kind(Syntax.reference(Occurrence.declaration(Source.original(),d))),Syntax.kind(Syntax.reference(Occurrence.declaration(Source.original(),s)))),Helper.not_some_id(6n,1n,{==},edge))
                                case Index.NextIndex{srr}:
                                  match srr:
                                    case Index.ZeroIndex{}:
                                      Index.absurd(Kinds.CanExtend(Syntax.kind(Syntax.reference(Occurrence.declaration(Source.original(),d))),Syntax.kind(Syntax.reference(Occurrence.declaration(Source.original(),s)))),Helper.not_some_id(6n,2n,{==},edge))
                                    case Index.NextIndex{srrr}:
                                      match srrr:
                                        case Index.ZeroIndex{}:
                                          Index.absurd(Kinds.CanExtend(Syntax.kind(Syntax.reference(Occurrence.declaration(Source.original(),d))),Syntax.kind(Syntax.reference(Occurrence.declaration(Source.original(),s)))),Helper.not_some_id(6n,3n,{==},edge))
                                        case Index.NextIndex{srrrr}:
                                          match srrrr:
                                            case Index.ZeroIndex{}:
                                              Index.absurd(Kinds.CanExtend(Syntax.kind(Syntax.reference(Occurrence.declaration(Source.original(),d))),Syntax.kind(Syntax.reference(Occurrence.declaration(Source.original(),s)))),Helper.not_some_id(6n,4n,{==},edge))
                                            case Index.NextIndex{srrrrr}:
                                              match srrrrr:
                                                case Index.ZeroIndex{}:
                                                  Index.absurd(Kinds.CanExtend(Syntax.kind(Syntax.reference(Occurrence.declaration(Source.original(),d))),Syntax.kind(Syntax.reference(Occurrence.declaration(Source.original(),s)))),Helper.not_some_id(6n,7n,{==},edge))
                                                case Index.NextIndex{srrrrrr}:
                                                  match srrrrrr:
                                                    case Index.ZeroIndex{}:
                                                      Index.absurd(Kinds.CanExtend(Syntax.kind(Syntax.reference(Occurrence.declaration(Source.original(),d))),Syntax.kind(Syntax.reference(Occurrence.declaration(Source.original(),s)))),Helper.not_some_id(6n,5n,{==},edge))
                                                    case Index.NextIndex{srrrrrrr}:
                                                      match srrrrrrr:
                                                        case Index.ZeroIndex{}:
                                                          Index.absurd(Kinds.CanExtend(Syntax.kind(Syntax.reference(Occurrence.declaration(Source.original(),d))),Syntax.kind(Syntax.reference(Occurrence.declaration(Source.original(),s)))),Helper.not_some_id(6n,8n,{==},edge))
                                                        case Index.NextIndex{srrrrrrrr}:
                                                          match srrrrrrrr:
                                                            case Index.ZeroIndex{}:
                                                              Kinds.sound(Syntax.ReferenceSet{},Syntax.ReferenceSet{},{==})
                                                            case Index.NextIndex{srrrrrrrrr}:
                                                              match srrrrrrrrr:
                        case Index.NextIndex{drrrrrr}:
                          match drrrrrr:
                            case Index.ZeroIndex{}:
                              Index.absurd(Kinds.CanExtend(Syntax.kind(Syntax.reference(Occurrence.declaration(Source.original(),d))),Syntax.kind(Syntax.reference(Occurrence.declaration(Source.original(),s)))),Helper.none_some(Context.DeclId,Occurrence.id(Source.original(),s),edge))
                            case Index.NextIndex{drrrrrrr}:
                              match drrrrrrr:
                                case Index.ZeroIndex{}:
                                  Index.absurd(Kinds.CanExtend(Syntax.kind(Syntax.reference(Occurrence.declaration(Source.original(),d))),Syntax.kind(Syntax.reference(Occurrence.declaration(Source.original(),s)))),Helper.none_some(Context.DeclId,Occurrence.id(Source.original(),s),edge))
                                case Index.NextIndex{drrrrrrrr}:
                                  match drrrrrrrr:
                                    case Index.ZeroIndex{}:
                                      Index.absurd(Kinds.CanExtend(Syntax.kind(Syntax.reference(Occurrence.declaration(Source.original(),d))),Syntax.kind(Syntax.reference(Occurrence.declaration(Source.original(),s)))),Helper.none_some(Context.DeclId,Occurrence.id(Source.original(),s),edge))
                                    case Index.NextIndex{drrrrrrrrr}:
                                      match drrrrrrrrr:

def inheritance_parent(+d: Occurrence.At(Source.original()),+s: Occurrence.At(Source.original()),edge: Occurrence.Super(Source.original(),s,d),present: ({Occurrence.parent(Source.original(),s) == None{} : Maybe<&2,Context.DeclId>} -> Empty)) -> {Occurrence.parent(Source.original(),d) == Occurrence.parent(Source.original(),s) : Maybe<&2,Context.DeclId>}:
  match d:
    case Index.ZeroIndex{}:
      Index.absurd({Occurrence.parent(Source.original(),d) == Occurrence.parent(Source.original(),s) : Maybe<&2,Context.DeclId>},Helper.none_some(Context.DeclId,Occurrence.id(Source.original(),s),edge))
    case Index.NextIndex{dr}:
      match dr:
        case Index.ZeroIndex{}:
          Index.absurd({Occurrence.parent(Source.original(),d) == Occurrence.parent(Source.original(),s) : Maybe<&2,Context.DeclId>},Helper.none_some(Context.DeclId,Occurrence.id(Source.original(),s),edge))
        case Index.NextIndex{drr}:
          match drr:
            case Index.ZeroIndex{}:
              Index.absurd({Occurrence.parent(Source.original(),d) == Occurrence.parent(Source.original(),s) : Maybe<&2,Context.DeclId>},Helper.none_some(Context.DeclId,Occurrence.id(Source.original(),s),edge))
            case Index.NextIndex{drrr}:
              match drrr:
                case Index.ZeroIndex{}:
                  Index.absurd({Occurrence.parent(Source.original(),d) == Occurrence.parent(Source.original(),s) : Maybe<&2,Context.DeclId>},Helper.none_some(Context.DeclId,Occurrence.id(Source.original(),s),edge))
                case Index.NextIndex{drrrr}:
                  match drrrr:
                    case Index.ZeroIndex{}:
                      Index.absurd({Occurrence.parent(Source.original(),d) == Occurrence.parent(Source.original(),s) : Maybe<&2,Context.DeclId>},Helper.none_some(Context.DeclId,Occurrence.id(Source.original(),s),edge))
                    case Index.NextIndex{drrrrr}:
                      match drrrrr:
                        case Index.ZeroIndex{}:
                          match s:
                            case Index.ZeroIndex{}:
                              Index.absurd({Occurrence.parent(Source.original(),d) == Occurrence.parent(Source.original(),s) : Maybe<&2,Context.DeclId>},Helper.not_some_id(6n,0n,{==},edge))
                            case Index.NextIndex{sr}:
                              match sr:
                                case Index.ZeroIndex{}:
                                  Index.absurd({Occurrence.parent(Source.original(),d) == Occurrence.parent(Source.original(),s) : Maybe<&2,Context.DeclId>},Helper.not_some_id(6n,1n,{==},edge))
                                case Index.NextIndex{srr}:
                                  match srr:
                                    case Index.ZeroIndex{}:
                                      Index.absurd({Occurrence.parent(Source.original(),d) == Occurrence.parent(Source.original(),s) : Maybe<&2,Context.DeclId>},Helper.not_some_id(6n,2n,{==},edge))
                                    case Index.NextIndex{srrr}:
                                      match srrr:
                                        case Index.ZeroIndex{}:
                                          Index.absurd({Occurrence.parent(Source.original(),d) == Occurrence.parent(Source.original(),s) : Maybe<&2,Context.DeclId>},Helper.not_some_id(6n,3n,{==},edge))
                                        case Index.NextIndex{srrrr}:
                                          match srrrr:
                                            case Index.ZeroIndex{}:
                                              Index.absurd({Occurrence.parent(Source.original(),d) == Occurrence.parent(Source.original(),s) : Maybe<&2,Context.DeclId>},Helper.not_some_id(6n,4n,{==},edge))
                                            case Index.NextIndex{srrrrr}:
                                              match srrrrr:
                                                case Index.ZeroIndex{}:
                                                  Index.absurd({Occurrence.parent(Source.original(),d) == Occurrence.parent(Source.original(),s) : Maybe<&2,Context.DeclId>},Helper.not_some_id(6n,7n,{==},edge))
                                                case Index.NextIndex{srrrrrr}:
                                                  match srrrrrr:
                                                    case Index.ZeroIndex{}:
                                                      Index.absurd({Occurrence.parent(Source.original(),d) == Occurrence.parent(Source.original(),s) : Maybe<&2,Context.DeclId>},Helper.not_some_id(6n,5n,{==},edge))
                                                    case Index.NextIndex{srrrrrrr}:
                                                      match srrrrrrr:
                                                        case Index.ZeroIndex{}:
                                                          Index.absurd({Occurrence.parent(Source.original(),d) == Occurrence.parent(Source.original(),s) : Maybe<&2,Context.DeclId>},Helper.not_some_id(6n,8n,{==},edge))
                                                        case Index.NextIndex{srrrrrrrr}:
                                                          match srrrrrrrr:
                                                            case Index.ZeroIndex{}:
                                                              Index.absurd({Occurrence.parent(Source.original(),d) == Occurrence.parent(Source.original(),s) : Maybe<&2,Context.DeclId>},present({==}))
                                                            case Index.NextIndex{srrrrrrrrr}:
                                                              match srrrrrrrrr:
                        case Index.NextIndex{drrrrrr}:
                          match drrrrrr:
                            case Index.ZeroIndex{}:
                              Index.absurd({Occurrence.parent(Source.original(),d) == Occurrence.parent(Source.original(),s) : Maybe<&2,Context.DeclId>},Helper.none_some(Context.DeclId,Occurrence.id(Source.original(),s),edge))
                            case Index.NextIndex{drrrrrrr}:
                              match drrrrrrr:
                                case Index.ZeroIndex{}:
                                  Index.absurd({Occurrence.parent(Source.original(),d) == Occurrence.parent(Source.original(),s) : Maybe<&2,Context.DeclId>},Helper.none_some(Context.DeclId,Occurrence.id(Source.original(),s),edge))
                                case Index.NextIndex{drrrrrrrr}:
                                  match drrrrrrrr:
                                    case Index.ZeroIndex{}:
                                      Index.absurd({Occurrence.parent(Source.original(),d) == Occurrence.parent(Source.original(),s) : Maybe<&2,Context.DeclId>},Helper.none_some(Context.DeclId,Occurrence.id(Source.original(),s),edge))
                                    case Index.NextIndex{drrrrrrrrr}:
                                      match drrrrrrrrr:

def bounds(+i: Occurrence.At(Source.original())) -> Defaults.ValidRange(Syntax.effective_multiplicity(Syntax.multiplicity(Occurrence.declaration(Source.original(),i)))) & Defaults.ValidRange(Defaults.group_range(Syntax.effective_group(Syntax.group(Occurrence.declaration(Source.original(),i))))):
  match i:
    case Index.ZeroIndex{}:
      (Unit{},Unit{})
    case Index.NextIndex{ir}:
      match ir:
        case Index.ZeroIndex{}:
          (Unit{},Unit{})
        case Index.NextIndex{irr}:
          match irr:
            case Index.ZeroIndex{}:
              (Unit{},Unit{})
            case Index.NextIndex{irrr}:
              match irrr:
                case Index.ZeroIndex{}:
                  (Unit{},Unit{})
                case Index.NextIndex{irrrr}:
                  match irrrr:
                    case Index.ZeroIndex{}:
                      (Unit{},Unit{})
                    case Index.NextIndex{irrrrr}:
                      match irrrrr:
                        case Index.ZeroIndex{}:
                          (Unit{},Unit{})
                        case Index.NextIndex{irrrrrr}:
                          match irrrrrr:
                            case Index.ZeroIndex{}:
                              (Unit{},Unit{})
                            case Index.NextIndex{irrrrrrr}:
                              match irrrrrrr:
                                case Index.ZeroIndex{}:
                                  (Unit{},Unit{})
                                case Index.NextIndex{irrrrrrrr}:
                                  match irrrrrrrr:
                                    case Index.ZeroIndex{}:
                                      (Unit{},Unit{})
                                    case Index.NextIndex{irrrrrrrrr}:
                                      match irrrrrrrrr:

def constraints(+i: Occurrence.At(Source.original()),+j: Occurrence.Constraints(Source.original(),i)) -> {Context.constraint_context(Occurrence.constraint(Source.original(),i,j)) == Occurrence.id(Source.original(),i) : Context.DeclId} & Resolution.Resolved(value => Occurrence.Known(Source.original(),value),Occurrence.constraint(Source.original(),i,j)):
  match i:
    case Index.ZeroIndex{}:
      match j:
    case Index.NextIndex{ir}:
      match ir:
        case Index.ZeroIndex{}:
          match j:
        case Index.NextIndex{irr}:
          match irr:
            case Index.ZeroIndex{}:
              match j:
            case Index.NextIndex{irrr}:
              match irrr:
                case Index.ZeroIndex{}:
                  match j:
                case Index.NextIndex{irrrr}:
                  match irrrr:
                    case Index.ZeroIndex{}:
                      match j:
                    case Index.NextIndex{irrrrr}:
                      match irrrrr:
                        case Index.ZeroIndex{}:
                          match j:
                        case Index.NextIndex{irrrrrr}:
                          match irrrrrr:
                            case Index.ZeroIndex{}:
                              match j:
                            case Index.NextIndex{irrrrrrr}:
                              match irrrrrrr:
                                case Index.ZeroIndex{}:
                                  match j:
                                case Index.NextIndex{irrrrrrrr}:
                                  match irrrrrrrr:
                                    case Index.ZeroIndex{}:
                                      match j:
                                    case Index.NextIndex{irrrrrrrrr}:
                                      match irrrrrrrrr:

def parents() -> Facts.ParentFacts(Source.original()):
  Finite.Cell{Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Unit{}}}}}}}}}},Finite.Cell{Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Unit{}}}}}}}}}},Finite.Cell{Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Unit{}}}}}}}}}},Finite.Cell{Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Unit{}}}}}}}}}},Finite.Cell{Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Unit{}}}}}}}}}},Finite.Cell{Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Unit{}}}}}}}}}},Finite.Cell{Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Unit{}}}}}}}}}},Finite.Cell{Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Unit{}}}}}}}}}},Finite.Cell{Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Unit{}}}}}}}}}},Unit{}}}}}}}}}}

def ranked() -> Facts.Ranked<Source.original()>:
  Facts.Ranked{[Rank.Entry{Context.DeclId{7n},1n}],Finite.Cell{Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Unit{}}}}}}}}}},Finite.Cell{Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Unit{}}}}}}}}}},Finite.Cell{Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Unit{}}}}}}}}}},Finite.Cell{Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Unit{}}}}}}}}}},Finite.Cell{Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Unit{}}}}}}}}}},Finite.Cell{Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Unit{}}}}}}}}}},Finite.Cell{Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Unit{}}}}}}}}}},Finite.Cell{Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Unit{}}}}}}}}}},Finite.Cell{Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Finite.Cell{Unit{},Unit{}}}}}}}}}},Unit{}}}}}}}}}}}

def defaults_finish(+i: Occurrence.At(Source.original()),+p: Maybe<&2,Occurrence.At(Source.original())>,+s: Maybe<&2,Occurrence.At(Source.original())>,+p0: Maybe<&2,Occurrence.At(Source.original())>,+s0: Maybe<&2,Occurrence.At(Source.original())>,
    hp: {Occurrence.option_id(Source.original(),p) == Occurrence.option_id(Source.original(),p0) : Maybe<&2,Context.DeclId>},
    hs: {Occurrence.option_id(Source.original(),s) == Occurrence.option_id(Source.original(),s0) : Maybe<&2,Context.DeclId>},
    proof: Defaults.Defaults(Occurrence.declaration(Source.original(),i),Occurrence.option_decl(Source.original(),p0),Occurrence.option_decl(Source.original(),s0))) -> Defaults.Defaults(Occurrence.declaration(Source.original(),i),Occurrence.option_decl(Source.original(),p),Occurrence.option_decl(Source.original(),s)):
  Helper.defaults_super(Occurrence.declaration(Source.original(),i),Occurrence.option_decl(Source.original(),p),Occurrence.option_decl(Source.original(),s0),Occurrence.option_decl(Source.original(),s),Equal.sym(Maybe<&2,Syntax.Declaration>,Occurrence.option_decl(Source.original(),s),Occurrence.option_decl(Source.original(),s0),Positions.select(s,s0,hs)),
    Helper.defaults_parent(Occurrence.declaration(Source.original(),i),Occurrence.option_decl(Source.original(),p0),Occurrence.option_decl(Source.original(),p),Occurrence.option_decl(Source.original(),s0),Equal.sym(Maybe<&2,Syntax.Declaration>,Occurrence.option_decl(Source.original(),p),Occurrence.option_decl(Source.original(),p0),Positions.select(p,p0,hp)),proof))

def defaults(+i: Occurrence.At(Source.original()),user: {Syntax.origin(Occurrence.declaration(Source.original(),i)) == Syntax.User{} : Syntax.Origin},+p: Maybe<&2,Occurrence.At(Source.original())>,+s: Maybe<&2,Occurrence.At(Source.original())>,hp: {Occurrence.option_id(Source.original(),p) == Occurrence.parent(Source.original(),i) : Maybe<&2,Context.DeclId>},hs: {Occurrence.option_id(Source.original(),s) == Syntax.super(Occurrence.declaration(Source.original(),i)) : Maybe<&2,Context.DeclId>}) -> Defaults.Defaults(Occurrence.declaration(Source.original(),i),Occurrence.option_decl(Source.original(),p),Occurrence.option_decl(Source.original(),s)):
  match i:
    case Index.ZeroIndex{}:
      defaults_finish(i,p,s,None{},None{},hp,hs,({==},({==},{==})))
    case Index.NextIndex{ir}:
      match ir:
        case Index.ZeroIndex{}:
          defaults_finish(i,p,s,Some{Positions.i0()},None{},hp,hs,({==},({==},{==})))
        case Index.NextIndex{irr}:
          match irr:
            case Index.ZeroIndex{}:
              defaults_finish(i,p,s,Some{Positions.i0()},None{},hp,hs,({==},({==},{==})))
            case Index.NextIndex{irrr}:
              match irrr:
                case Index.ZeroIndex{}:
                  defaults_finish(i,p,s,Some{Positions.i0()},None{},hp,hs,({==},({==},{==})))
                case Index.NextIndex{irrrr}:
                  match irrrr:
                    case Index.ZeroIndex{}:
                      defaults_finish(i,p,s,Some{Positions.i0()},None{},hp,hs,({==},({==},{==})))
                    case Index.NextIndex{irrrrr}:
                      match irrrrr:
                        case Index.ZeroIndex{}:
                          defaults_finish(i,p,s,Some{Positions.i0()},Some{Positions.i8()},hp,hs,({==},({==},{==})))
                        case Index.NextIndex{irrrrrr}:
                          match irrrrrr:
                            case Index.ZeroIndex{}:
                              defaults_finish(i,p,s,None{},None{},hp,hs,({==},({==},{==})))
                            case Index.NextIndex{irrrrrrr}:
                              match irrrrrrr:
                                case Index.ZeroIndex{}:
                                  defaults_finish(i,p,s,Some{Positions.i6()},None{},hp,hs,({==},({==},{==})))
                                case Index.NextIndex{irrrrrrrr}:
                                  match irrrrrrrr:
                                    case Index.ZeroIndex{}:
                                      defaults_finish(i,p,s,None{},None{},hp,hs,({==},({==},{==})))
                                    case Index.NextIndex{irrrrrrrrr}:
                                      match irrrrrrrrr:

# [proof->req~clafer-input-wellformedness~1]

def sample_valid() -> Input.WellFormed<Source.original()>:
  Input.WellFormed{Positions.unique(),root_exists(),root_origin,root_shape,parent_exists,parents(),parentless,nested,primitive_shape,unique_domains,targets,supers,kind,inheritance_parent,ranked(),bounds,defaults,constraints}
