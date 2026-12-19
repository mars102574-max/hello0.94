import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1211
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3613392896
theorem step0 : Link 3613392896 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3613392896 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3613392896 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3613392896 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3613392896 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1723 (select marks 3) ⟨3972959270054094738505,3972961316654944071518,24197952415745,24197962752852,p1211,true⟩) 3975258529255137526576 3975260577031158009914 24198590366177 24198600707380 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1723 ⟨3972959270054094738505,3972961316654944071518,24197952415745,24197962752852,p1211,true⟩) 3975258529255137526576 3975260577031158009914 24198590366177 24198600707380 = true :=
  Parallel.done (i:=1723) mask leaf

end Psi094.Range32.Chunks.C1211
