import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1470
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4156555264
theorem step0 : Link 4156555264 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4156555264 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4156555264 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4156555264 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4156555264 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1982 (select marks 3) ⟨4570181862154856428351,4570184260725880892089,24351926828224,24351938226195,p1470,true⟩) 4572482962678367400038 4572485362618992278171 24352481434449 24352492836516 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1982 ⟨4570181862154856428351,4570184260725880892089,24351926828224,24351938226195,p1470,true⟩) 4572482962678367400038 4572485362618992278171 24352481434449 24352492836516 = true :=
  Parallel.done (i:=1982) mask leaf

end Psi094.Range32.Chunks.C1470
