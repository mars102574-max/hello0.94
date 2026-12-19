import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1054
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3284140032
theorem step0 : Link 3284140032 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3284140032 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3284140032 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3284140032 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3284140032 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1566 (select marks 3) ⟨3610926066163610401387,3610927924570714074596,24092902850733,24092912544768,p1054,true⟩) 3613236994638811477817 3613238854041669151545 24093604739016 24093614437147 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1566 ⟨3610926066163610401387,3610927924570714074596,24092902850733,24092912544768,p1054,true⟩) 3613236994638811477817 3613238854041669151545 24093604739016 24093614437147 = true :=
  Parallel.done (i:=1566) mask leaf

end Psi094.Range32.Chunks.C1054
