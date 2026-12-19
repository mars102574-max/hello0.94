import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C0994
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3158310912
theorem step0 : Link 3158310912 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3158310912 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3158310912 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3158310912 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3158310912 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1506 (select marks 3) ⟨3472593096488622809401,3472594886893864521452,24049947855132,24049957303407,p0994,true⟩) 3474896851818836162528 3474898643341523582223 24050677697924 24050687150295 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1506 ⟨3472593096488622809401,3472594886893864521452,24049947855132,24049957303407,p0994,true⟩) 3474896851818836162528 3474898643341523582223 24050677697924 24050687150295 = true :=
  Parallel.done (i:=1506) mask leaf

end Psi094.Range32.Chunks.C0994
