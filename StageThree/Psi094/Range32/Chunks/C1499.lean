import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1499
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4217372672
theorem step0 : Link 4217372672 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4217372672 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4217372672 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4217372672 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4217372672 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 2011 (select marks 3) ⟨4637041170267996641769,4637043611757682665842,24367897906315,24367909423070,p1499,true⟩) 4639345729017849326943 4639348171903142314188 24368444516690 24368456037541 = true := by decide +kernel

theorem ok : finalOK (runWide bank 2011 ⟨4637041170267996641769,4637043611757682665842,24367897906315,24367909423070,p1499,true⟩) 4639345729017849326943 4639348171903142314188 24368444516690 24368456037541 = true :=
  Parallel.done (i:=2011) mask leaf

end Psi094.Range32.Chunks.C1499
