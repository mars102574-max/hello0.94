import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1119
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3420454912
theorem step0 : Link 3420454912 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3420454912 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3420454912 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3420454912 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3420454912 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1631 (select marks 3) ⟨3760800615169095053069,3760802549563250512286,24137618435171,24137628395446,p1119,true⟩) 3763113296795511649849 3763115232207223519920 24138292359668 24138302324039 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1631 ⟨3760800615169095053069,3760802549563250512286,24137618435171,24137628395446,p1119,true⟩) 3763113296795511649849 3763115232207223519920 24138292359668 24138302324039 = true :=
  Parallel.done (i:=1631) mask leaf

end Psi094.Range32.Chunks.C1119
