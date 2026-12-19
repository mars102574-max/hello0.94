import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1254
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3703570432
theorem step0 : Link 3703570432 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3703570432 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3703570432 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3703570432 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3703570432 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1766 (select marks 3) ⟨4072131956621962555996,4072134057193900324859,24225055433924,24225065947159,p1254,true⟩) 4074436321815531739893 4074438423742642863438 24225677855346 24225688372677 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1766 ⟨4072131956621962555996,4072134057193900324859,24225055433924,24225065947159,p1254,true⟩) 4074436321815531739893 4074438423742642863438 24225677855346 24225688372677 = true :=
  Parallel.done (i:=1766) mask leaf

end Psi094.Range32.Chunks.C1254
