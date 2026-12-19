import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1098
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3376414720
theorem step0 : Link 3376414720 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3376414720 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3376414720 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3376414720 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3376414720 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1610 (select marks 3) ⟨3712380707750745931743,3712382616956836414757,24123369754435,24123379628694,p1098,true⟩) 3714684425510282857506 3714686335919846724359 24124052466556 24124062344911 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1610 ⟨3712380707750745931743,3712382616956836414757,24123369754435,24123379628694,p1098,true⟩) 3714684425510282857506 3714686335919846724359 24124052466556 24124062344911 = true :=
  Parallel.done (i:=1610) mask leaf

end Psi094.Range32.Chunks.C1098
