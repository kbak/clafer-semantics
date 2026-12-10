import Base
import ./SourceFixture.bend as Source
import ./NameFixture.bend as Original
import ./MovedFixture.bend as Moved
import ./Code.bend as Labels
import ../../FormalCD/structure/Name.bend as Name
import ../../DPGraph/semantic/Function.bend as Fn

# [impl->req~clafer-mcs-disciplines~1]
def parent_named() -> Bool:
  True{}

def code_at(choice: Bool) -> Labels.Code<Source.Owner,Source.Maps(),Source.ClassRef,Source.MapRef>:
  match choice:
    case True{}: Original.code()
    case False{}: Moved.code()

def code() -> Labels.Code<Source.Owner,Source.Maps(),Source.ClassRef,Source.MapRef>:
  code_at(parent_named())

def live_at(+choice: Bool) -> Fn.Realizes(Source.Maps(),Name.Name,Labels.map_names(Source.Owner,Source.Maps(),Source.ClassRef,Source.MapRef,code_at(choice))):
  match choice:
    case True{}: Original.map_live()
    case False{}: Moved.map_live()

def read(+edge: Source.Maps()) -> Name.Name:
  Fn.observe(Source.Maps(),Name.Name,Labels.map_names(Source.Owner,Source.Maps(),Source.ClassRef,Source.MapRef,code()),edge,live_at(parent_named()))

# [proof->req~clafer-mcs-disciplines~1]
def class_refs_retained(+choice: Bool) -> Fn.Same(Source.Owner,Source.ClassRef,Labels.class_referents(Source.Owner,Source.Maps(),Source.ClassRef,Source.MapRef,code_at(choice)),Labels.class_referents(Source.Owner,Source.Maps(),Source.ClassRef,Source.MapRef,Original.code())):
  match choice:
    case True{}: Fn.refl(Source.Owner,Source.ClassRef,Labels.class_referents(Source.Owner,Source.Maps(),Source.ClassRef,Source.MapRef,Original.code()))
    case False{}: Fn.refl(Source.Owner,Source.ClassRef,Labels.class_referents(Source.Owner,Source.Maps(),Source.ClassRef,Source.MapRef,Original.code()))

# [proof->req~clafer-mcs-disciplines~1]
def map_refs_retained(+choice: Bool) -> Fn.Same(Source.Maps(),Source.MapRef,Labels.map_referents(Source.Owner,Source.Maps(),Source.ClassRef,Source.MapRef,code_at(choice)),Labels.map_referents(Source.Owner,Source.Maps(),Source.ClassRef,Source.MapRef,Original.code())):
  match choice:
    case True{}: Fn.refl(Source.Maps(),Source.MapRef,Labels.map_referents(Source.Owner,Source.Maps(),Source.ClassRef,Source.MapRef,Original.code()))
    case False{}: Fn.refl(Source.Maps(),Source.MapRef,Labels.map_referents(Source.Owner,Source.Maps(),Source.ClassRef,Source.MapRef,Original.code()))

# [proof->req~clafer-mcs-disciplines~1]
def class_names_retained(+choice: Bool) -> Fn.Same(Source.Owner,Name.Name,Labels.class_names(Source.Owner,Source.Maps(),Source.ClassRef,Source.MapRef,code_at(choice)),Labels.class_names(Source.Owner,Source.Maps(),Source.ClassRef,Source.MapRef,Original.code())):
  match choice:
    case True{}: Fn.refl(Source.Owner,Name.Name,Labels.class_names(Source.Owner,Source.Maps(),Source.ClassRef,Source.MapRef,Original.code()))
    case False{}: Fn.refl(Source.Owner,Name.Name,Labels.class_names(Source.Owner,Source.Maps(),Source.ClassRef,Source.MapRef,Original.code()))
