import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1252
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3699376128
theorem step0 : Link 3699376128 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3699376128 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3699376128 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3699376128 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3699376128 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1764 (select marks 3) ⟨4067520617901655180508,4067522716357278395844,24223809533040,24223820038083,p1252,true⟩) 4069828643716561530172 4069830743231258536044 24224432659959 24224443169098 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1764 ⟨4067520617901655180508,4067522716357278395844,24223809533040,24223820038083,p1252,true⟩) 4069828643716561530172 4069830743231258536044 24224432659959 24224443169098 = true :=
  Parallel.done (i:=1764) mask leaf

end Psi094.Range32.Chunks.C1252
