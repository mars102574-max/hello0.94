import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C0992
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3154116608
theorem step0 : Link 3154116608 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3154116608 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3154116608 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3154116608 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3154116608 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1504 (select marks 3) ⟨3467979999906824807665,3467981788077214649044,24048486714545,24048496154628,p0992,true⟩) 3470287715609872953978 3470289504969402992774 24049217527553 24049226971732 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1504 ⟨3467979999906824807665,3467981788077214649044,24048486714545,24048496154628,p0992,true⟩) 3470287715609872953978 3470289504969402992774 24049217527553 24049226971732 = true :=
  Parallel.done (i:=1504) mask leaf

end Psi094.Range32.Chunks.C0992
