import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1402
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4013948928
theorem step0 : Link 4013948928 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4013948928 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4013948928 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4013948928 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4013948928 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1914 (select marks 3) ⟨4413383933590063205962,4413386233239386432243,24313541785123,24313552904566,p1402,true⟩) 4415686793364678078093 4415689094538328443771 24314116090183 24314127213722 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1914 ⟨4413383933590063205962,4413386233239386432243,24313541785123,24313552904566,p1402,true⟩) 4415686793364678078093 4415689094538328443771 24314116090183 24314127213722 = true :=
  Parallel.done (i:=1914) mask leaf

end Psi094.Range32.Chunks.C1402
