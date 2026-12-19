import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0465
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2048917504,2051014656]. -/
theorem ok :
    finalOK (runWide bank 977 ⟨2252810286079097019306,2252811573297078625816,23574162015340,23574169296831,p0465,true⟩)
      2255124345675819333994 2255125633722406092302 23575286833518 23575294119105 = true := by decide +kernel

end Psi094.Range32.Chunks.C0465
