import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1215
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3621781504
theorem step0 : Link 3621781504 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3621781504 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3621781504 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3621781504 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3621781504 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1727 (select marks 3) ⟨3982189085290565199555,3982191137012696735160,24200501999561,24200512353052,p1215,true⟩) 3984497359531491123903 3984499412300618360032 24201138472819 24201148830406 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1727 ⟨3982189085290565199555,3982191137012696735160,24200501999561,24200512353052,p1215,true⟩) 3984497359531491123903 3984499412300618360032 24201138472819 24201148830406 = true :=
  Parallel.done (i:=1727) mask leaf

end Psi094.Range32.Chunks.C1215
