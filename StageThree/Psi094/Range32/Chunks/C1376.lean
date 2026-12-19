import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1376
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3959422976
theorem step0 : Link 3959422976 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3959422976 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3959422976 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3959422976 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3959422976 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1888 (select marks 3) ⟨4353448721337431841993,4353450984540566104915,24298503579553,24298514592500,p1376,true⟩) 4355756948681075660018 4355759213576660132811 24299085791424 24299096808467 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1888 ⟨4353448721337431841993,4353450984540566104915,24298503579553,24298514592500,p1376,true⟩) 4355756948681075660018 4355759213576660132811 24299085791424 24299096808467 = true :=
  Parallel.done (i:=1888) mask leaf

end Psi094.Range32.Chunks.C1376
