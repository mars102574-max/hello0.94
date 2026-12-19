import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0224
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1543503872,1545601024]. -/
theorem ok :
    finalOK (runWide bank 736 ⟨1697106386325397696930,1697107481135625260740,23262718600397,23262724894752,p0224,true⟩)
      1699412784328620843169 1699413879908921568190 23264211486532 23264217784983 = true := by decide +kernel

end Psi094.Range32.Chunks.C0224
