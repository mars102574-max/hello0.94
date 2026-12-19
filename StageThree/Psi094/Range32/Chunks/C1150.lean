import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1150
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3485466624
theorem step0 : Link 3485466624 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3485466624 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3485466624 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3485466624 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3485466624 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1662 (select marks 3) ⟨3832299200986748306775,3832301172032035448068,24158320376782,24158330464033,p1150,true⟩) 3834608237619750411072 3834610209935832593936 24158981734814 24158991826161 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1662 ⟨3832299200986748306775,3832301172032035448068,24158320376782,24158330464033,p1150,true⟩) 3834608237619750411072 3834610209935832593936 24158981734814 24158991826161 = true :=
  Parallel.done (i:=1662) mask leaf

end Psi094.Range32.Chunks.C1150
