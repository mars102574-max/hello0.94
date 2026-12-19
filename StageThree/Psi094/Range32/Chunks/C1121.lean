import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1121
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3424649216
theorem step0 : Link 3424649216 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3424649216 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3424649216 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3424649216 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3424649216 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1633 (select marks 3) ⟨3765420309967505785942,3765422246499306360790,24138965871346,24138975839813,p1121,true⟩) 3767724490801895494017 3767726428453286225095 24139638970710 24139648943273 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1633 ⟨3765420309967505785942,3765422246499306360790,24138965871346,24138975839813,p1121,true⟩) 3767724490801895494017 3767726428453286225095 24139638970710 24139648943273 = true :=
  Parallel.done (i:=1633) mask leaf

end Psi094.Range32.Chunks.C1121
