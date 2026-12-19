import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1064
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3305111552
theorem step0 : Link 3305111552 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3305111552 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3305111552 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3305111552 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3305111552 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1576 (select marks 3) ⟨3633986679130372931517,3633988548739196644968,24099901651875,24099911386870,p1064,true⟩) 3636295097461627051386 3636296968246678570679 24100599087948 24100608827039 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1576 ⟨3633986679130372931517,3633988548739196644968,24099901651875,24099911386870,p1064,true⟩) 3636295097461627051386 3636296968246678570679 24100599087948 24100608827039 = true :=
  Parallel.done (i:=1576) mask leaf

end Psi094.Range32.Chunks.C1064
