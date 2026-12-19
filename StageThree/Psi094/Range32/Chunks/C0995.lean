import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C0995
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3160408064
theorem step0 : Link 3160408064 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3160408064 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3160408064 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3160408064 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3160408064 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1507 (select marks 3) ⟨3474896851818836162528,3474898643341523582223,24050677697924,24050687150295,p0995,true⟩) 3477202288465357699566 3477204080962582700967 24051407056576 24051416513043 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1507 ⟨3474896851818836162528,3474898643341523582223,24050677697924,24050687150295,p0995,true⟩) 3477202288465357699566 3477204080962582700967 24051407056576 24051416513043 = true :=
  Parallel.done (i:=1507) mask leaf

end Psi094.Range32.Chunks.C0995
