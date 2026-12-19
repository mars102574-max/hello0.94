import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C0961
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3089104896
theorem step0 : Link 3089104896 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3089104896 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3089104896 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3089104896 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3089104896 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1473 (select marks 3) ⟨3396506549781953545969,3396508303921430795456,24025587160908,24025596474015,p0961,true⟩) 3398813053902370126703 3398814809070723890799 24026333349074 24026342666277 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1473 ⟨3396506549781953545969,3396508303921430795456,24025587160908,24025596474015,p0961,true⟩) 3398813053902370126703 3398814809070723890799 24026333349074 24026342666277 = true :=
  Parallel.done (i:=1473) mask leaf

end Psi094.Range32.Chunks.C0961
