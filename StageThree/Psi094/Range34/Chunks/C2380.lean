import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2380
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 9286189056
theorem step0 : Link 9286189056 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 9286189056 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 9286189056 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 9286189056 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 9286189056 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 9286189056 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 9286189056 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 9286189056 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 9286189056 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 9286189056 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 9286189056 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4428 (select marks 9) ⟨10210277677500098393979,10210283911488509858167,25235753879296,25235775296083,Data.p2380,true⟩) 10212588451126018838835 10212594687097890122123 25236002157587 25236023578470 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4428 ⟨10210277677500098393979,10210283911488509858167,25235753879296,25235775296083,Data.p2380,true⟩) 10212588451126018838835 10212594687097890122123 25236002157587 25236023578470 = true :=
  finish (i:=4428) mask leaf

end Psi094.Range34.Chunks.C2380
