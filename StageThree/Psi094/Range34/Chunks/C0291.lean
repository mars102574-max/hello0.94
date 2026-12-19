import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0291
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 4905238528
theorem step0 : Link 4905238528 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4905238528 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4905238528 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4905238528 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 4905238528 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 4905238528 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 4905238528 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 4905238528 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 4905238528 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2339 (select marks 7) ⟨5393364756778271392256,5393367604752970103569,24534023829865,24534036690108,Data.p0291,true⟩) 5395678631823980508151 5395681481055032601756 24534493804597 24534506668936 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2339 ⟨5393364756778271392256,5393367604752970103569,24534023829865,24534036690108,Data.p0291,true⟩) 5395678631823980508151 5395681481055032601756 24534493804597 24534506668936 = true :=
  finish (i:=2339) mask leaf

end Psi094.Range34.Chunks.C0291
