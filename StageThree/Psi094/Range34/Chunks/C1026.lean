import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1026
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6446645248
theorem step0 : Link 6446645248 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6446645248 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6446645248 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6446645248 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6446645248 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6446645248 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6446645248 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6446645248 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6446645248 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3074 (select marks 7) ⟨7088147959430172526563,7088151822328670912189,24834470325738,24834486196541,Data.p1026,true⟩) 7090451298592307049365 7090455162995355481892 24834827946137 24834843821036 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3074 ⟨7088147959430172526563,7088151822328670912189,24834470325738,24834486196541,Data.p1026,true⟩) 7090451298592307049365 7090455162995355481892 24834827946137 24834843821036 = true :=
  finish (i:=3074) mask leaf

end Psi094.Range34.Chunks.C1026
