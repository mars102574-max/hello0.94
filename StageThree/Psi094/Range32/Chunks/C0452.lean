import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0452
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2021654528,2023751680]. -/
theorem ok :
    finalOK (runWide bank 964 ⟨2222841864572621668837,2222843141019633302625,23559433689981,23559440918224,p0452,true⟩)
      2225142204348912854655 2225143481626423494509 23560573669051 23560580901390 = true := by decide +kernel

end Psi094.Range32.Chunks.C0452
