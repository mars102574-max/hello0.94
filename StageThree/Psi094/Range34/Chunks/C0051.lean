import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0051
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4401922048
theorem step0 : Link 4401922048 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4401922048 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4401922048 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4401922048 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4401922048 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2099 (select marks 3) ⟨4839964873600076375530,4839967430649766974706,24414988598949,24415000476152,Data.p0051,true⟩) 4842273860427160803840 4842276418648637781511 24415512298177 24415524179476 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2099 ⟨4839964873600076375530,4839967430649766974706,24414988598949,24415000476152,Data.p0051,true⟩) 4842273860427160803840 4842276418648637781511 24415512298177 24415524179476 = true :=
  finish (i:=2099) mask leaf
end Psi094.Range34.Chunks.C0051
