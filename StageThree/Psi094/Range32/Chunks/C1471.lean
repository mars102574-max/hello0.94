import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1471
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4158652416
theorem step0 : Link 4158652416 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4158652416 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4158652416 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4158652416 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4158652416 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1983 (select marks 3) ⟨4572482962678367400038,4572485362618992278171,24352481434449,24352492836516,p1471,true⟩) 4574792212757488600507 4574794614313922589530 24353035761062 24353047167225 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1983 ⟨4572482962678367400038,4572485362618992278171,24352481434449,24352492836516,p1471,true⟩) 4574792212757488600507 4574794614313922589530 24353035761062 24353047167225 = true :=
  Parallel.done (i:=1983) mask leaf

end Psi094.Range32.Chunks.C1471
