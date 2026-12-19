import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1371
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3948937216
theorem step0 : Link 3948937216 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3948937216 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3948937216 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3948937216 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3948937216 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1883 (select marks 3) ⟨4341914562210139942120,4341916818547305803257,24295587886821,24295598879288,p1371,true⟩) 4344228197994731779679 4344230455628424224347 24296171644248 24296182640811 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1883 ⟨4341914562210139942120,4341916818547305803257,24295587886821,24295598879288,p1371,true⟩) 4344228197994731779679 4344230455628424224347 24296171644248 24296182640811 = true :=
  Parallel.done (i:=1883) mask leaf

end Psi094.Range32.Chunks.C1371
