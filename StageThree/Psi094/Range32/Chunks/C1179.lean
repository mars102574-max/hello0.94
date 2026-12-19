import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1179
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3546284032
theorem step0 : Link 3546284032 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3546284032 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3546284032 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3546284032 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3546284032 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1691 (select marks 3) ⟨3899180858938858090702,3899182865880866843671,24177340070848,24177350276883,p1179,true⟩) 3901489862076203429368 3901491870422335807716 24177990090150 24178000300281 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1691 ⟨3899180858938858090702,3899182865880866843671,24177340070848,24177350276883,p1179,true⟩) 3901489862076203429368 3901491870422335807716 24177990090150 24178000300281 = true :=
  Parallel.done (i:=1691) mask leaf

end Psi094.Range32.Chunks.C1179
