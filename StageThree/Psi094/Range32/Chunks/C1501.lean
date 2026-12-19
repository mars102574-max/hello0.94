import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1501
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4221566976
theorem step0 : Link 4221566976 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4221566976 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4221566976 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4221566976 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4221566976 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 2013 (select marks 3) ⟨4641648584842020820456,4641651029122987260374,24368990855455,24369002380402,p1501,true⟩) 4643963080029107004205 4643965525455509286971 24369536922883 24369548451926 = true := by decide +kernel

theorem ok : finalOK (runWide bank 2013 ⟨4641648584842020820456,4641651029122987260374,24368990855455,24369002380402,p1501,true⟩) 4643963080029107004205 4643965525455509286971 24369536922883 24369548451926 = true :=
  Parallel.done (i:=2013) mask leaf

end Psi094.Range32.Chunks.C1501
