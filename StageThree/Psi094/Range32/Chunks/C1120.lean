import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1120
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3422552064
theorem step0 : Link 3422552064 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3422552064 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3422552064 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3422552064 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3422552064 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1632 (select marks 3) ⟨3763113296795511649849,3763115232207223519920,24138292359668,24138302324039,p1120,true⟩) 3765420309967505785942 3765422246499306360790 24138965871346 24138975839813 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1632 ⟨3763113296795511649849,3763115232207223519920,24138292359668,24138302324039,p1120,true⟩) 3765420309967505785942 3765422246499306360790 24138965871346 24138975839813 = true :=
  Parallel.done (i:=1632) mask leaf

end Psi094.Range32.Chunks.C1120
