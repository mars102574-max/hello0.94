import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1229
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3651141632
theorem step0 : Link 3651141632 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3651141632 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3651141632 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3651141632 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3651141632 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1741 (select marks 3) ⟨4014490827351114932229,4014492896222836353806,24209379270960,24209389681795,p1229,true⟩) 4016798749610617661014 4016800819673312009710 24210010627553 24210021042484 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1741 ⟨4014490827351114932229,4014492896222836353806,24209379270960,24209389681795,p1229,true⟩) 4016798749610617661014 4016800819673312009710 24210010627553 24210021042484 = true :=
  Parallel.done (i:=1741) mask leaf

end Psi094.Range32.Chunks.C1229
