import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0466
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2051014656,2053111808]. -/
theorem ok :
    finalOK (runWide bank 978 ⟨2255124345675819333994,2255125633722406092302,23575286833518,23575294119105,p0466,true⟩)
      2257425525301152545042 2257426814183783920514 23576410502162 23576417791845 = true := by decide +kernel

end Psi094.Range32.Chunks.C0466
