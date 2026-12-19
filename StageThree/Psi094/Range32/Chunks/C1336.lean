import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1336
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3875536896
theorem step0 : Link 3875536896 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3875536896 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3875536896 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3875536896 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3875536896 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1848 (select marks 3) ⟨4261220138687991479544,4261222347770229412521,24274958629907,24274969479014,p1336,true⟩) 4263526854432201246219 4263529064623126341972 24275553440410 24275564293613 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1848 ⟨4261220138687991479544,4261222347770229412521,24274958629907,24274969479014,p1336,true⟩) 4263526854432201246219 4263529064623126341972 24275553440410 24275564293613 = true :=
  Parallel.done (i:=1848) mask leaf

end Psi094.Range32.Chunks.C1336
