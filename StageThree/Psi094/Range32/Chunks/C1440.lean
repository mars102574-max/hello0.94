import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1440
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4093640704
theorem step0 : Link 4093640704 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4093640704 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4093640704 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4093640704 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4093640704 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1952 (select marks 3) ⟨4500994598533892498060,4500996954412180188861,24335157206752,24335168481843,p1440,true⟩) 4503301050506463360576 4503303407732448722885 24335720334499 24335731613686 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1952 ⟨4500994598533892498060,4500996954412180188861,24335157206752,24335168481843,p1440,true⟩) 4503301050506463360576 4503303407732448722885 24335720334499 24335731613686 = true :=
  Parallel.done (i:=1952) mask leaf

end Psi094.Range32.Chunks.C1440
