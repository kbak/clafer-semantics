import Base
import ../../DPGraph/semantic/Function.bend as Fn

# Cojoining already supplies each head's owner. This inverse description retains
# that same witness function; its executable observation is proved separately.
def Choice(-C: Data,-V: Data,heads: Fn.Code<C,V>,-v: V) -> Type:
  &c: C -> Fn.At(C,V,heads,c,v)

def select(-C: Data,-V: Data,-heads: Fn.Code<C,V>,-v: V,given: Choice(C,V,heads,v)) -> C:
  match given:
    case (c,same): c

def selected(-C: Data,-V: Data,+heads: Fn.Code<C,V>,-v: V,given: Choice(C,V,heads,v)) -> Fn.At(C,V,heads,select(C,V,heads,v,given),v):
  match given:
    case (c,same): same

# [impl->req~clafer-gluing-formalcd~1]
def inverse(-C: Data,-V: Data,-heads: Fn.Code<C,V>,given: @+v: V -> Choice(C,V,heads,v)) -> Fn.Code<V,C>:
  Fn.Code{v => select(C,V,heads,v,given(v))}

# [proof->req~clafer-gluing-formalcd~1]
def right(-C: Data,-V: Data,+heads: Fn.Code<C,V>,given: @+v: V -> Choice(C,V,heads,v)) -> Fn.Same(V,V,Fn.compose(V,C,V,inverse(C,V,heads,given),heads),Fn.identity(V)):
  match heads:
    case Fn.Code{head}:
      v => Equal.sym(V,v,head(select(C,V,heads,v,given(v))),selected(C,V,heads,v,given(v)))

def selected_live(-C: Data,-V: Data,-heads: Fn.Code<C,V>,-v: V,given: Choice(C,V,heads,v)) -> &c: C -> {c == select(C,V,heads,v,given) : C}:
  match given:
    case (c,same): (c,{==})

# [proof->req~clafer-gluing-formalcd~1]
def live(-C: Data,-V: Data,+heads: Fn.Code<C,V>,given: @+v: V -> Choice(C,V,heads,v)) -> Fn.Realizes(V,C,inverse(C,V,heads,given)):
  v => selected_live(C,V,heads,v,given(v))

def Injective(-C: Data,-V: Data,heads: Fn.Code<C,V>) -> Type:
  match heads:
    case Fn.Code{head}: @+c: C -> @+d: C -> {head(c) == head(d) : V} -> {c == d : C}

def unique(-C: Data,-V: Data,+heads: Fn.Code<C,V>,injective: Injective(C,V,heads),-v: V,first: Choice(C,V,heads,v),second: Choice(C,V,heads,v)) -> {select(C,V,heads,v,first) == select(C,V,heads,v,second) : C}:
  match heads:
    case Fn.Code{head}:
      match first:
        case (+c,hc):
          match second:
            case (+d,hd): injective(c,d,Equal.trans(V,head(c),v,head(d),Equal.sym(V,v,head(c),hc),hd))

# Any two cojoining owner selections induce the same semantic inverse.
# [proof->req~clafer-gluing-formalcd~1]
def independent(-C: Data,-V: Data,+heads: Fn.Code<C,V>,injective: Injective(C,V,heads),first: @+v: V -> Choice(C,V,heads,v),second: @+v: V -> Choice(C,V,heads,v)) -> Fn.Same(V,C,inverse(C,V,heads,first),inverse(C,V,heads,second)):
  v => unique(C,V,heads,injective,v,first(v),second(v))

def selected_left(-C: Data,-V: Data,+heads: Fn.Code<C,V>,injective: Injective(C,V,heads),+c: C,-v: V,equal: Fn.At(C,V,heads,c,v),given: Choice(C,V,heads,v)) -> {select(C,V,heads,v,given) == c : C}:
  match heads:
    case Fn.Code{head}:
      match given:
        case (+d,hd): injective(d,c,Equal.trans(V,head(d),v,head(c),Equal.sym(V,v,head(d),hd),equal))

def left_observed(-C: Data,-V: Data,+heads: Fn.Code<C,V>,injective: Injective(C,V,heads),given: @+v: V -> Choice(C,V,heads,v),+c: C,observed: Fn.RealizationAt(C,V,heads,c)) -> Fn.At(C,C,Fn.compose(C,V,C,heads,inverse(C,V,heads,given)),c,c):
  match heads:
    case Fn.Code{head}:
      match observed:
        case (v,equal):
          +v: V = v
          +equal: {v == head(c) : V} = equal
          Equal.sym(C,select(C,V,heads,head(c),given(head(c))),c,
            Equal.trans(C,select(C,V,heads,head(c),given(head(c))),select(C,V,heads,v,given(v)),c,
              Equal.cong(V,C,x => select(C,V,heads,x,given(x)),head(c),v,Equal.sym(V,v,head(c),equal)),
              selected_left(C,V,heads,injective,c,v,equal,given(v))))

# The only evaluation premise observes the same head function.
# [proof->req~clafer-gluing-formalcd~1]
def left(-C: Data,-V: Data,+heads: Fn.Code<C,V>,injective: Injective(C,V,heads),given: @+v: V -> Choice(C,V,heads,v),heads_live: Fn.Realizes(C,V,heads)) -> Fn.Same(C,C,Fn.compose(C,V,C,heads,inverse(C,V,heads,given)),Fn.identity(C)):
  match heads:
    case Fn.Code{head}:
      c => Equal.sym(C,c,select(C,V,heads,head(c),given(head(c))),left_observed(C,V,heads,injective,given,c,heads_live(c)))
