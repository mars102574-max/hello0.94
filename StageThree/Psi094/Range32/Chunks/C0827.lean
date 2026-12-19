import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0827
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2808086528,2810183680]. -/
theorem ok :
    finalOK (runWide bank 1339 ⟨3087525009702030184823,3087526625491183453496,23920718169691,23920726933934,p0827,true⟩)
      3089830312732106365934 3089831929523229064614 23921539004816 23921547773155 = true := by decide +kernel

end Psi094.Range32.Chunks.C0827
