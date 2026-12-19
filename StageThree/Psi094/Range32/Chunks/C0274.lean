import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0274
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1648361472,1650458624]. -/
theorem ok :
    finalOK (runWide bank 786 ⟨1812399232841203990967,1812400366392379448063,23334985760817,23334992259972,p0274,true⟩)
      1814704343378905376783 1814705477708026866501 23336383739767 23336390243018 = true := by decide +kernel

end Psi094.Range32.Chunks.C0274
