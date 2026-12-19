import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0250
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4819255296
theorem step0 : Link 4819255296 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4819255296 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4819255296 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4819255296 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4819255296 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2298 (select marks 3) ⟨5298837945799339563482,5298840742590797456547,24514579828245,24514592520552,Data.p0250,true⟩) 5301139519563449114139 5301142317590568466310 24515058186304 24515070882707 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2298 ⟨5298837945799339563482,5298840742590797456547,24514579828245,24514592520552,Data.p0250,true⟩) 5301139519563449114139 5301142317590568466310 24515058186304 24515070882707 = true :=
  finish (i:=2298) mask leaf
end Psi094.Range34.Chunks.C0250
