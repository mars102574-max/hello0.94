import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0326
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1757413376,1759510528]. -/
theorem ok :
    finalOK (runWide bank 838 ⟨1932294915145113124903,1932296089530117586849,23405421823157,23405428535304,p0326,true⟩)
      1934604392724850201026 1934605567902054029568 23406733105505 23406739821748 = true := by decide +kernel

end Psi094.Range32.Chunks.C0326
