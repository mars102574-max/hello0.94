import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0209
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1512046592,1514143744]. -/
theorem ok :
    finalOK (runWide bank 721 ⟨1662518504951796879597,1662519588237072568542,23240078603345,23240084836259,p0209,true⟩)
      1664821555988013949196 1664822640039282253569 23241602525685 23241608762695 = true := by decide +kernel

end Psi094.Range32.Chunks.C0209
