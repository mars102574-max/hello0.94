import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1357
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3919577088
theorem step0 : Link 3919577088 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3919577088 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3919577088 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3919577088 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3919577088 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1869 (select marks 3) ⟨4309631779114298186573,4309634016450028067882,24287382571803,24287393506926,p1357,true⟩) 4311938051786751740711 4311940290404829534667 24287970700780 24287981639999 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1869 ⟨4309631779114298186573,4309634016450028067882,24287382571803,24287393506926,p1357,true⟩) 4311938051786751740711 4311940290404829534667 24287970700780 24287981639999 = true :=
  Parallel.done (i:=1869) mask leaf

end Psi094.Range32.Chunks.C1357
