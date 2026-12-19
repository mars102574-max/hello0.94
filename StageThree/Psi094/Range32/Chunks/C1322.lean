import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1322
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3846176768
theorem step0 : Link 3846176768 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3846176768 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3846176768 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3846176768 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3846176768 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1834 (select marks 3) ⟨4228942501482185833626,4228944691652229157500,24266597318070,24266608109833,p1322,true⟩) 4231240875851307766114 4231243067120823637354 24267196667894 24267207463753 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1834 ⟨4228942501482185833626,4228944691652229157500,24266597318070,24266608109833,p1322,true⟩) 4231240875851307766114 4231243067120823637354 24267196667894 24267207463753 = true :=
  Parallel.done (i:=1834) mask leaf

end Psi094.Range32.Chunks.C1322
