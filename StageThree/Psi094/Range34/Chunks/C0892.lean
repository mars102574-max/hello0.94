import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0892
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6165626880
theorem step0 : Link 6165626880 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6165626880 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6165626880 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6165626880 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6165626880 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6165626880 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6165626880 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6165626880 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6165626880 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2940 (select marks 7) ⟨6779198897622496294788,6779202561532224694425,24785465357340,24785480679279,Data.p0892,true⟩) 6781505301707242265889 6781508967076908264450 24785839274801 24785854600836 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2940 ⟨6779198897622496294788,6779202561532224694425,24785465357340,24785480679279,Data.p0892,true⟩) 6781505301707242265889 6781508967076908264450 24785839274801 24785854600836 = true :=
  finish (i:=2940) mask leaf

end Psi094.Range34.Chunks.C0892
