import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0210
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1514143744,1516240896]. -/
theorem ok :
    finalOK (runWide bank 722 ⟨1664821555988013949196,1664822640039282253569,23241602525685,23241608762695,p0210,true⟩)
      1667130289558197927860 1667131374378187714336 23243124338776 23243130579882 = true := by decide +kernel

end Psi094.Range32.Chunks.C0210
