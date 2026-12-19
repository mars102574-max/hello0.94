import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1382
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3972005888
theorem step0 : Link 3972005888 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3972005888 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3972005888 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3972005888 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3972005888 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1894 (select marks 3) ⟨4367281541197517004749,4367283813042599474236,24301992235279,24302003272802,p1382,true⟩) 4369588459470950776090 4369590732817673437420 24302572603232 24302583644851 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1894 ⟨4367281541197517004749,4367283813042599474236,24301992235279,24302003272802,p1382,true⟩) 4369588459470950776090 4369590732817673437420 24302572603232 24302583644851 = true :=
  Parallel.done (i:=1894) mask leaf

end Psi094.Range32.Chunks.C1382
