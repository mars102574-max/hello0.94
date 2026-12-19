import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1260
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3716153344
theorem step0 : Link 3716153344 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3716153344 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3716153344 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3716153344 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3716153344 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1772 (select marks 3) ⟨4085964546763631251544,4085966655635301030796,24228784688158,24228795225969,p1260,true⟩) 4088270401337306878562 4088272511439304620111 24229405002676 24229415544583 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1772 ⟨4085964546763631251544,4085966655635301030796,24228784688158,24228795225969,p1260,true⟩) 4088270401337306878562 4088272511439304620111 24229405002676 24229415544583 = true :=
  Parallel.done (i:=1772) mask leaf

end Psi094.Range32.Chunks.C1260
