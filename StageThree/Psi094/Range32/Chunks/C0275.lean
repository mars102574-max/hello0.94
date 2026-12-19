import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0275
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1650458624,1652555776]. -/
theorem ok :
    finalOK (runWide bank 787 ⟨1814704343378905376783,1814705477708026866501,23336383739767,23336390243018,p0275,true⟩)
      1817007281539128606160 1817008416647480125152 23337779943502 23337786450849 = true := by decide +kernel

end Psi094.Range32.Chunks.C0275
