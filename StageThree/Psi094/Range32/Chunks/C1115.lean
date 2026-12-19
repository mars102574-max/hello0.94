import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1115
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3412066304
theorem step0 : Link 3412066304 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3412066304 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3412066304 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3412066304 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3412066304 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1627 (select marks 3) ⟨3751574671559747143394,3751576601068344269252,24134918598858,24134928542749,p1115,true⟩) 3753880505590859364664 3753882436319225690755 24135594179701 24135604127688 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1627 ⟨3751574671559747143394,3751576601068344269252,24134918598858,24134928542749,p1115,true⟩) 3753880505590859364664 3753882436319225690755 24135594179701 24135604127688 = true :=
  Parallel.done (i:=1627) mask leaf

end Psi094.Range32.Chunks.C1115
