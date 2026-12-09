import Base
import ../../DPGraph/pushout/Bank.bend as Bank
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Semantics.bend as Semantics
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ./Builtins.bend as Builtins
import ./Cancel.bend as Cancel
import ./Candidate.bend as Candidate
import ./Code.bend as Vocabulary
import ./Coherence.bend as Coherence
import ./Embed.bend as Embed
import ./Extension.bend as Extension
import ./Fixture.bend as Fixture
import ./Formula.bend as Formula
import ./FormulaEquality.bend as FormulaEquality
import ./Injective.bend as Injective
import ./Meaning.bend as Meaning
import ./LAWS.bend as Laws

# [proof->req~formalcd-signature-extension~1]
def Laws.projection_vertex():
  {==}

# [proof->req~formalcd-signature-extension~1]
def Laws.projection_edge():
  {==}

# [proof->req~formalcd-signature-extension~1]
def Laws.actual_output():
  {==}

# [proof->req~formalcd-signature-extension~1]
def Laws.isolated_center(n):
  {==}

# [proof->req~formalcd-signature-extension~1]
def Laws.repeated_arguments():
  {==}

# [proof->req~formalcd-signature-extension~1]
def Laws.coherence_identity_reflect(A):
  Coherence.identity_reflect(A)

# [proof->req~formalcd-signature-extension~1]
def Laws.coherence_left_reflect(A,B):
  Coherence.left_reflect(A,B)

# [proof->req~formalcd-signature-extension~1]
def Laws.formula_refl(S,A,R,V,E,f):
  Formula.refl(S,A,R,V,E,f)

# [proof->req~formalcd-signature-extension~1]
def Laws.formula_cast_valid(S,A,R,arity,V,E,target,p,q,same,b,valid):
  Formula.cast_valid(S,A,R,arity,V,E,target,p,q,same,b,valid)

# [proof->req~formalcd-signature-extension~1]
def Laws.formula_translate_symbol(S,A,R,V,E,W,F,formula,map):
  Formula.translate_symbol(S,A,R,V,E,W,F,formula,map)

# [proof->req~formalcd-signature-extension~1]
def Laws.embed_valid_at(S,A,R,arity,include,V,E,target,code,p,b,at,bv):
  Embed.valid_at(S,A,R,arity,include,V,E,target,code,p,b,at,bv)

# [proof->req~formalcd-signature-extension~1]
def Laws.embed_translate(S,A,R,include,V,E,W,F,code,p,b,map):
  Embed.translate(S,A,R,include,V,E,W,F,code,p,b,map)

# [proof->req~formalcd-signature-extension~1]
def Laws.embed_injective_at(S,A,R,arity,include,V,E,code,p,b,c,at,same):
  Embed.injective_at(S,A,R,arity,include,V,E,code,p,b,c,at,same)

# [proof->req~formalcd-signature-extension~1]
def Laws.embed_formula(S,A,R,arity,include,V,E,target,code,p,b,symbols,at,bv):
  Embed.formula(S,A,R,arity,include,V,E,target,code,p,b,symbols,at,bv)

# [proof->req~formalcd-signature-extension~1]
def Laws.injective_formulas(S,A,R,arity,include,V,E,code,p,q,b,c,injective,at,same):
  Injective.formulas(S,A,R,arity,include,V,E,code,p,q,b,c,injective,at,same)

# [proof->req~formalcd-signature-extension~1]
def Laws.formulaequality_sym(S,A,R,V,E,f,g,same):
  FormulaEquality.sym(S,A,R,V,E,f,g,same)

# [proof->req~formalcd-signature-extension~1]
def Laws.formulaequality_trans(S,A,R,V,E,f,g,h,first,second):
  FormulaEquality.trans(S,A,R,V,E,f,g,h,first,second)

# [proof->req~formalcd-signature-extension~1]
def Laws.formulaequality_actual_injective(S,A,R,arity,include,V,E,code,p,q,b,c,actual_first,actual_second,injective,at,first,second,same):
  FormulaEquality.actual_injective(S,A,R,arity,include,V,E,code,p,q,b,c,actual_first,actual_second,injective,at,first,second,same)

# [proof->req~formalcd-signature-extension~1]
def Laws.formulaequality_embedded_injective(S,A,R,arity,include,V,E,target,code,p,q,b,c,injective,at,first,second,same):
  FormulaEquality.embedded_injective(S,A,R,arity,include,V,E,target,code,p,q,b,c,injective,at,first,second,same)

# [proof->req~formalcd-signature-extension~1]
def Laws.builtins_valid():
  Builtins.valid()

# [proof->req~formalcd-signature-extension~1]
def Laws.extension_valid(S,A,R,extra):
  Extension.valid(S,A,R,extra)

# [proof->req~formalcd-signature-extension~1]
def Laws.extension_signature(S,A,R,extra,signature):
  Extension.signature(S,A,R,extra,signature)

# [proof->req~formalcd-signature-extension~1]
def Laws.extension_interpretation(S,A,R,U,G,omega,endpoints,original,extra,oi,ei):
  Extension.interpretation(S,A,R,U,G,omega,endpoints,original,extra,oi,ei)

# [proof->req~formalcd-signature-extension~1]
def Laws.extension_recover_forward(S,A,R,U,G,original,extra,respects,p,b,sat):
  Extension.recover_forward(S,A,R,U,G,original,extra,respects,p,b,sat)

# [proof->req~formalcd-signature-extension~1]
def Laws.extension_recover_backward(S,A,R,U,G,original,extra,respects,p,b,sat):
  Extension.recover_backward(S,A,R,U,G,original,extra,respects,p,b,sat)

# [proof->req~formalcd-signature-extension~1]
def Laws.meaning_satisfies_forward(S,A,R,include,V,E,U,G,code,meaning,p,b,map,sat):
  Meaning.satisfies_forward(S,A,R,include,V,E,U,G,code,meaning,p,b,map,sat)

# [proof->req~formalcd-signature-extension~1]
def Laws.meaning_satisfies_backward(S,A,R,include,V,E,U,G,code,meaning,p,b,map,sat):
  Meaning.satisfies_backward(S,A,R,include,V,E,U,G,code,meaning,p,b,map,sat)

# [proof->req~formalcd-signature-extension~1]
def Laws.meaning_respects(S,A,R,arity,include,U,G,code,meaning,symbols,ext,p,b,c,at,same,sat):
  Meaning.respects(S,A,R,arity,include,U,G,code,meaning,symbols,ext,p,b,c,at,same,sat)

# [proof->req~formalcd-signature-extension~1]
def Laws.meaning_interpretation(S,A,R,arity,include,U,G,code,vocabulary,interpretation):
  Meaning.interpretation(S,A,R,arity,include,U,G,code,vocabulary,interpretation)

# [proof->req~formalcd-signature-extension~1]
def Laws.fixture_perm_valid(enabled):
  Fixture.perm_valid(enabled)

# [proof->req~formalcd-signature-extension~1]
def Laws.fixture_perm_inverse(enabled):
  Fixture.perm_inverse(enabled)

# [proof->req~formalcd-signature-extension~1]
def Laws.fixture_vocabulary():
  Fixture.vocabulary()

# [proof->req~formalcd-signature-extension~1]
def Laws.fixture_included():
  Fixture.included()

# [proof->req~formalcd-signature-extension~1]
def Laws.fixture_repeated_included():
  Fixture.repeated_included()

# [proof->req~formalcd-signature-extension~1]
def Laws.fixture_isolated_included(value):
  Fixture.isolated_included(value)

# [proof->req~formalcd-signature-extension~1]
def Laws.fixture_interpretation():
  Fixture.interpretation()

# [proof->req~formalcd-signature-extension~1]
def Laws.fixture_restricted_interpretation():
  Fixture.restricted_interpretation()

# [proof->req~formalcd-signature-extension~1]
def Laws.fixture_satisfies_permuted():
  Fixture.satisfies_permuted()

# [proof->req~formalcd-signature-extension~1]
def Laws.fixture_recovered():
  Fixture.recovered()

# [proof->req~formalcd-signature-extension~1]
def Laws.fixture_extra_satisfied():
  Fixture.extra_satisfied()

# [proof->req~formalcd-signature-extension~1]
def Laws.fixture_actual_injectivity(a,b,first,second,same):
  Fixture.actual_injectivity(a,b,first,second,same)

# [proof->req~formalcd-signature-extension~1]
def Laws.observations():
  {==}
