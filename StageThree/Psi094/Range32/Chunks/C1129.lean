import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1129
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3441426432
theorem step0 : Link 3441426432 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3441426432 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3441426432 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3441426432 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3441426432 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1641 (select marks 3) ⟨3783860211615662429561,3783862157547600843143,24144339163736,24144349164971,p1129,true⟩) 3786172293470418458197 3786174240530366773591 24145008982674 24145018988005 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1641 ⟨3783860211615662429561,3783862157547600843143,24144339163736,24144349164971,p1129,true⟩) 3786172293470418458197 3786174240530366773591 24145008982674 24145018988005 = true :=
  Parallel.done (i:=1641) mask leaf

end Psi094.Range32.Chunks.C1129
