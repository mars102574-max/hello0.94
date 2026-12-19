import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1074
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3326083072
theorem step0 : Link 3326083072 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3326083072 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3326083072 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3326083072 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3326083072 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1586 (select marks 3) ⟨3657054399812057332048,3657056280763538829296,24106856184359,24106865960314,p1074,true⟩) 3659358525933035040381 3659360408079624416850 24107549224338 24107559004389 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1586 ⟨3657054399812057332048,3657056280763538829296,24106856184359,24106865960314,p1074,true⟩) 3659358525933035040381 3659360408079624416850 24107549224338 24107559004389 = true :=
  Parallel.done (i:=1586) mask leaf

end Psi094.Range32.Chunks.C1074
