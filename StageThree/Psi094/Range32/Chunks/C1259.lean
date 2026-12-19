import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1259
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3714056192
theorem step0 : Link 3714056192 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3714056192 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3714056192 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3714056192 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3714056192 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1771 (select marks 3) ⟨4083655439980046339049,4083657547639381981199,24228164023513,24228174557228,p1259,true⟩) 4085964546763631251544 4085966655635301030796 24228784688158 24228795225969 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1771 ⟨4083655439980046339049,4083657547639381981199,24228164023513,24228174557228,p1259,true⟩) 4085964546763631251544 4085966655635301030796 24228784688158 24228795225969 = true :=
  Parallel.done (i:=1771) mask leaf

end Psi094.Range32.Chunks.C1259
