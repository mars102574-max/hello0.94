import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0032
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4362076160
theorem step0 : Link 4362076160 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4362076160 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4362076160 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4362076160 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4362076160 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2080 (select marks 3) ⟨4796166601978489559358,4796169136829829685503,24404990624266,24405002423645,Data.p0032,true⟩) 4798472672758485167775 4798475208773707949900 24405519106162 24405530909637 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2080 ⟨4796166601978489559358,4796169136829829685503,24404990624266,24405002423645,Data.p0032,true⟩) 4798472672758485167775 4798475208773707949900 24405519106162 24405530909637 = true :=
  finish (i:=2080) mask leaf
end Psi094.Range34.Chunks.C0032
