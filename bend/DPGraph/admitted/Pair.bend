import Base

# Raw link pairs contain no membership or equality certificates.
type LinkPair<-L: Data, -K: Data> is Data:
  LinkPair{+left: L, +right: K}

def left(-L: Data, -K: Data, p: LinkPair<L,K>) -> L:
  match p:
    case LinkPair{l,k}:
      l

def right(-L: Data, -K: Data, p: LinkPair<L,K>) -> K:
  match p:
    case LinkPair{l,k}:
      k

def ext(-L: Data, -K: Data, -l: L, -l2: L, -k: K, -k2: K,
        hl: {l == l2 : L}, hk: {k == k2 : K}) -> {LinkPair{l,k} == LinkPair{l2,k2} : LinkPair<L,K>}:
  %hl : {LinkPair{l,k} == LinkPair{_,k2} : LinkPair<L,K>}
  %hk : {LinkPair{l,k} == LinkPair{l,_} : LinkPair<L,K>}
  {==}
