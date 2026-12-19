import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1474
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4164943872
theorem step0 : Link 4164943872 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4164943872 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4164943872 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4164943872 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4164943872 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1986 (select marks 3) ⟨4579393445854466306303,4579395849911011411776,24354143576591,24354154990946,p1474,true⟩) 4581696846310566901672 4581699251527253306036 24354697066060 24354708484511 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1986 ⟨4579393445854466306303,4579395849911011411776,24354143576591,24354154990946,p1474,true⟩) 4581696846310566901672 4581699251527253306036 24354697066060 24354708484511 = true :=
  Parallel.done (i:=1986) mask leaf

end Psi094.Range32.Chunks.C1474
