import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1145
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3474980864
theorem step0 : Link 3474980864 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3474980864 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3474980864 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3474980864 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3474980864 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1657 (select marks 3) ⟨3820764998091606886292,3820766962887728273238,24155007606267,24155017673038,p1145,true⟩) 3823071603435014438912 3823073569366723521467 24155670959355 24155681030222 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1657 ⟨3820764998091606886292,3820766962887728273238,24155007606267,24155017673038,p1145,true⟩) 3823071603435014438912 3823073569366723521467 24155670959355 24155681030222 = true :=
  Parallel.done (i:=1657) mask leaf

end Psi094.Range32.Chunks.C1145
