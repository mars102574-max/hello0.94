import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C0960
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3087007744
theorem step0 : Link 3087007744 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3087007744 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3087007744 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3087007744 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3087007744 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1472 (select marks 3) ⟨3394205306755112041271,3394207059868340396760,24024840465991,24024849775002,p0960,true⟩) 3396506549781953545969 3396508303921430795456 24025587160908 24025596474015 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1472 ⟨3394205306755112041271,3394207059868340396760,24024840465991,24024849775002,p0960,true⟩) 3396506549781953545969 3396508303921430795456 24025587160908 24025596474015 = true :=
  Parallel.done (i:=1472) mask leaf

end Psi094.Range32.Chunks.C0960
