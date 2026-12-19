import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0684
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2508193792,2510290944]. -/
theorem ok :
    finalOK (runWide bank 1196 ⟨2757774714564810438657,2757776193358718014478,23796539192522,23796547371037,p0684,true⟩)
      2760080750712384843155 2760082230450424069403 23797458130321 23797466312932 = true := by decide +kernel

end Psi094.Range32.Chunks.C0684
