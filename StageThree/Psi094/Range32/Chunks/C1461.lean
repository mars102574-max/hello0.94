import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1461
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4137680896
theorem step0 : Link 4137680896 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4137680896 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4137680896 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4137680896 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4137680896 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1973 (select marks 3) ⟨4549434536295395165132,4549436922292067979776,24346922742957,24346934104064,p1461,true⟩) 4551735516974514822035 4551737904569674379856 24347479878439 24347491243642 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1973 ⟨4549434536295395165132,4549436922292067979776,24346922742957,24346934104064,p1461,true⟩) 4551735516974514822035 4551737904569674379856 24347479878439 24347491243642 = true :=
  Parallel.done (i:=1973) mask leaf

end Psi094.Range32.Chunks.C1461
