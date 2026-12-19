import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0148
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4605345792
theorem step0 : Link 4605345792 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4605345792 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4605345792 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4605345792 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4605345792 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2196 (select marks 3) ⟨5063627213250364394679,5063629885468962174249,24464660430079,24464672704594,Data.p0148,true⟩) 5065935930154166027647 5065938603577409951802 24465161002014 24465173280625 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2196 ⟨5063627213250364394679,5063629885468962174249,24464660430079,24464672704594,Data.p0148,true⟩) 5065935930154166027647 5065938603577409951802 24465161002014 24465173280625 = true :=
  finish (i:=2196) mask leaf
end Psi094.Range34.Chunks.C0148
