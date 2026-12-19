import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0717
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5798625280
theorem step0 : Link 5798625280 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5798625280 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5798625280 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5798625280 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5798625280 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5798625280 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5798625280 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5798625280 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5798625280 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2765 (select marks 7) ⟨6375659192358565458314,6375662605720939793737,24717989923714,24718004528853,Data.p0717,true⟩) 6377967500421914279950 6377970915185003348266 24718387502727 24718402111962 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2765 ⟨6375659192358565458314,6375662605720939793737,24717989923714,24718004528853,Data.p0717,true⟩) 6377967500421914279950 6377970915185003348266 24718387502727 24718402111962 = true :=
  finish (i:=2765) mask leaf

end Psi094.Range34.Chunks.C0717
