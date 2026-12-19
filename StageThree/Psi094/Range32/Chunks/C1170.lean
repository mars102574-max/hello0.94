import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1170
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3527409664
theorem step0 : Link 3527409664 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3527409664 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3527409664 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3527409664 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3527409664 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1682 (select marks 3) ⟨3878431788051047997828,3878433783752020370617,24171472539196,24171482708367,p1170,true⟩) 3880733245242984423626 3880735242332925003602 24172126035580 24172136208847 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1682 ⟨3878431788051047997828,3878433783752020370617,24171472539196,24171482708367,p1170,true⟩) 3880733245242984423626 3880735242332925003602 24172126035580 24172136208847 = true :=
  Parallel.done (i:=1682) mask leaf

end Psi094.Range32.Chunks.C1170
