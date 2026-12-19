import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0296
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1694498816,1696595968]. -/
theorem ok :
    finalOK (runWide bank 808 ⟨1863124314635904945238,1863125465383529635812,23365338034122,23365344623389,p0296,true⟩)
      1865431265035650501982 1865432416569927906776 23366697972727 23366704566090 = true := by decide +kernel

end Psi094.Range32.Chunks.C0296
