import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1356
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3917479936
theorem step0 : Link 3917479936 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3917479936 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3917479936 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3917479936 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3917479936 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1868 (select marks 3) ⟨4307325732457916805711,4307327968134750275614,24286794128043,24286805059070,p1356,true⟩) 4309631779114298186573 4309634016450028067882 24287382571803 24287393506926 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1868 ⟨4307325732457916805711,4307327968134750275614,24286794128043,24286805059070,p1356,true⟩) 4309631779114298186573 4309634016450028067882 24287382571803 24287393506926 = true :=
  Parallel.done (i:=1868) mask leaf

end Psi094.Range32.Chunks.C1356
