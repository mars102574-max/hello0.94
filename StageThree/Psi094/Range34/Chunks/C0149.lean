import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0149
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4607442944
theorem step0 : Link 4607442944 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4607442944 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4607442944 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4607442944 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4607442944 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2197 (select marks 3) ⟨5065935930154166027647,5065938603577409951802,24465161002014,24465173280625,Data.p0149,true⟩) 5068243238582161489844 5068245913209651323175 24465661346162 24465673628869 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2197 ⟨5065935930154166027647,5065938603577409951802,24465161002014,24465173280625,Data.p0149,true⟩) 5068243238582161489844 5068245913209651323175 24465661346162 24465673628869 = true :=
  finish (i:=2197) mask leaf
end Psi094.Range34.Chunks.C0149
