import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1394
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3997171712
theorem step0 : Link 3997171712 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3997171712 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3997171712 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3997171712 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3997171712 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1906 (select marks 3) ⟨4394943835553728662765,4394946123867320332453,24308936513391,24308947600066,p1394,true⟩) 4397254451656073591681 4397256741077192170162 24309513228341 24309524319112 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1906 ⟨4394943835553728662765,4394946123867320332453,24308936513391,24308947600066,p1394,true⟩) 4397254451656073591681 4397256741077192170162 24309513228341 24309524319112 = true :=
  Parallel.done (i:=1906) mask leaf

end Psi094.Range32.Chunks.C1394
