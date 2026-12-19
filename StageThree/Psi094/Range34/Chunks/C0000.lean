import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0000
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4294967296
theorem step0 : Link 4294967296 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4294967296 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4294967296 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4294967296 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4294967296 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2048 (select marks 3) ⟨4722353865701271474152,4722356363444560657007,24387943668709,24387955337016,Data.p0000,true⟩) 4724658283447257866166 4724660782342770175491 24388480406245 24388492078648 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2048 ⟨4722353865701271474152,4722356363444560657007,24387943668709,24387955337016,Data.p0000,true⟩) 4724658283447257866166 4724660782342770175491 24388480406245 24388492078648 = true :=
  finish (i:=2048) mask leaf
end Psi094.Range34.Chunks.C0000
