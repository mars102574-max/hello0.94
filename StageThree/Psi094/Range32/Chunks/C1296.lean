import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1296
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3791650816
theorem step0 : Link 3791650816 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3791650816 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3791650816 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3791650816 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3791650816 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1808 (select marks 3) ⟨4168989019048672249584,4168991174280283339867,24250898430396,24250909115663,p1296,true⟩) 4171295490216646352789 4171297646685529919956 24251506396844 24251517086207 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1808 ⟨4168989019048672249584,4168991174280283339867,24250898430396,24250909115663,p1296,true⟩) 4171295490216646352789 4171297646685529919956 24251506396844 24251517086207 = true :=
  Parallel.done (i:=1808) mask leaf

end Psi094.Range32.Chunks.C1296
