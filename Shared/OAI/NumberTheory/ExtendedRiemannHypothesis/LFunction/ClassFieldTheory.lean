module

public import OAI.NumberTheory.Transcendence.Arith.CFT.Spec
import OAI.NumberTheory.Transcendence.Arith.Thesis.LTheory
import OAI.NumberTheory.Transcendence.Arith.CFT.Reciprocity
import OAI.NumberTheory.Transcendence.Arith.CFT.Existence
import OAI.NumberTheory.Transcendence.Arith.CFT.Lower
import OAI.NumberTheory.Transcendence.Arith.Cyclo.Auxiliary
import OAI.NumberTheory.Transcendence.Arith.Prime.Chebotarev

open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.CFT

public theorem OAI.NumberTheory.ExtendedRiemannHypothesis.classFieldTheory : CFT.Full := by
  have : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
  have := CycloAux.assemblyStep
  have := Descent.Counts.assemblyStep NormBound.assemblyStep UpperNorm.assemblyStep
  have := Reciprocity.assemblyStep
  have := Existence.assemblyStep WeakExistence.assemblyStep
  exact CFT.Full.assemblyStep
