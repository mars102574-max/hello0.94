import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C0962
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3091202048
theorem step0 : Link 3091202048 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3091202048 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3091202048 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3091202048 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3091202048 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1474 (select marks 3) ⟨3398813053902370126703,3398814809070723890799,24026333349074,24026342666277,p0962,true⟩) 3401113178417432647568 3401114934677358059823 24027079031176 24027088352475 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1474 ⟨3398813053902370126703,3398814809070723890799,24026333349074,24026342666277,p0962,true⟩) 3401113178417432647568 3401114934677358059823 24027079031176 24027088352475 = true :=
  Parallel.done (i:=1474) mask leaf

end Psi094.Range32.Chunks.C0962
