import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0131
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4569694208
theorem step0 : Link 4569694208 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4569694208 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4569694208 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4569694208 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4569694208 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2179 (select marks 3) ⟨5024436566669011258395,5024439218449071263470,24456115652603,24456127857486,Data.p0131,true⟩) 5026741701586940932453 5026744354563988112633 24456620129001 24456632337980 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2179 ⟨5024436566669011258395,5024439218449071263470,24456115652603,24456127857486,Data.p0131,true⟩) 5026741701586940932453 5026744354563988112633 24456620129001 24456632337980 = true :=
  finish (i:=2179) mask leaf
end Psi094.Range34.Chunks.C0131
