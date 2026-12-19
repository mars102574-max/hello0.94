import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0007
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4309647360
theorem step0 : Link 4309647360 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4309647360 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4309647360 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4309647360 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4309647360 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2055 (select marks 3) ⟨4738484532355256344858,4738487038204192605158,24391695340214,24391707037193,Data.p0007,true⟩) 4740791670514238206935 4740794177519135660551 24392230249795 24392241950870 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2055 ⟨4738484532355256344858,4738487038204192605158,24391695340214,24391707037193,Data.p0007,true⟩) 4740791670514238206935 4740794177519135660551 24392230249795 24392241950870 = true :=
  finish (i:=2055) mask leaf
end Psi094.Range34.Chunks.C0007
