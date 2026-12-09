import Base
import ./LAWS.bend as Laws
import ./Declarations.bend as ExportDeclarations
import ./ArityLaws.bend as ExportArityLaws
import ./Classifier.bend as ExportClassifier
import ./Separation.bend as ExportSeparation
import ./Bank.bend as ExportBank
import ./Enumeration.bend as ExportEnumeration

def Laws.declarations_declaration_index(d):
  ExportDeclarations.declaration_index(d)

def Laws.declarations_index_declaration(i):
  ExportDeclarations.index_declaration(i)

def Laws.aritylaws_arrow_index(d,a):
  ExportArityLaws.arrow_index(d,a)

def Laws.aritylaws_index_arrow(d,i):
  ExportArityLaws.index_arrow(d,i)

def Laws.classifier_classifies(d,i):
  ExportClassifier.classifies(d,i)

def Laws.classifier_supported():
  ExportClassifier.supported()

def Laws.separation_separated():
  ExportSeparation.separated()

def Laws.bank_unique(f,g,same):
  ExportBank.unique(f,g,same)

def Laws.bank_exact():
  ExportBank.exact()

def Laws.bank_arguments():
  ExportBank.arguments()

def Laws.enumeration_thirty_formulas():
  ExportEnumeration.thirty_formulas()

def Laws.enumeration_forty_six_arguments():
  ExportEnumeration.forty_six_arguments()

def Laws.enumeration_declaration_at(i):
  ExportEnumeration.declaration_at(i)

def Laws.enumeration_arrow_length(d):
  ExportEnumeration.arrow_length(d)

def Laws.enumeration_arrow_at(d,i):
  ExportEnumeration.arrow_at(d,i)
