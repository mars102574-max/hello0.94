import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0657
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5672796160
theorem step0 : Link 5672796160 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5672796160 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5672796160 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5672796160 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5672796160 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5672796160 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5672796160 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5672796160 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5672796160 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2705 (select marks 7) ⟨6237317854721331928880,6237321184609946719765,24693868192363,24693882551742,Data.p0657,true⟩) 6239623836464710134137 6239627167731743396528 24694274588560 24694288952035 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2705 ⟨6237317854721331928880,6237321184609946719765,24693868192363,24693882551742,Data.p0657,true⟩) 6239623836464710134137 6239627167731743396528 24694274588560 24694288952035 = true :=
  finish (i:=2705) mask leaf

end Psi094.Range34.Chunks.C0657
