import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1175
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3537895424
theorem step0 : Link 3537895424 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3537895424 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3537895424 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3537895424 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3537895424 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1687 (select marks 3) ⟨3889966984088703135855,3889968986413831776252,24174736143945,24174746333596,p1175,true⟩) 3892265560949621790839 3892267564425970004616 24175387704036 24175397897783 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1687 ⟨3889966984088703135855,3889968986413831776252,24174736143945,24174746333596,p1175,true⟩) 3892265560949621790839 3892267564425970004616 24175387704036 24175397897783 = true :=
  Parallel.done (i:=1687) mask leaf

end Psi094.Range32.Chunks.C1175
