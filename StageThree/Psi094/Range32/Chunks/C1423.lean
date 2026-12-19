import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1423
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4057989120
theorem step0 : Link 4057989120 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4057989120 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4057989120 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4057989120 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4057989120 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1935 (select marks 3) ⟨4461802782578642090492,4461805113892025051747,24325539642073,24325550847532,p1423,true⟩) 4464111521981457032007 4464113854848030229760 24326107715944 24326118925499 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1935 ⟨4461802782578642090492,4461805113892025051747,24325539642073,24325550847532,p1423,true⟩) 4464111521981457032007 4464113854848030229760 24326107715944 24326118925499 = true :=
  Parallel.done (i:=1935) mask leaf

end Psi094.Range32.Chunks.C1423
