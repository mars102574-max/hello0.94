import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0281
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1663041536,1665138688]. -/
theorem ok :
    finalOK (runWide bank 793 ⟨1828531014222677178549,1828532153228006453236,23344734490940,23344741018767,p0281,true⟩)
      1830833060102893462246 1830834199887525091143 23346120137303 23346126669226 = true := by decide +kernel

end Psi094.Range32.Chunks.C0281
