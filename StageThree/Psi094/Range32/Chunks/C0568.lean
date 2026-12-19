import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0568
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2264924160,2267021312]. -/
theorem ok :
    finalOK (runWide bank 1080 ⟨2490307026979701052564,2490308401787652464426,23684365490006,23684373193385,p0568,true⟩)
      2492616633792750294358 2492618009472085555980 23685383083191 23685390790666 = true := by decide +kernel

end Psi094.Range32.Chunks.C0568
