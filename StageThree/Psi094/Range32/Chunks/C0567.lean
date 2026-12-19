import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0567
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2262827008,2264924160]. -/
theorem ok :
    finalOK (runWide bank 1079 ⟨2488002872048419908135,2488004245987374492697,23683346954172,23683354653455,p0567,true⟩)
      2490307026979701052564 2490308401787652464426 23684365490006 23684373193385 = true := by decide +kernel

end Psi094.Range32.Chunks.C0567
