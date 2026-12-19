import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0773
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2694840320,2696937472]. -/
theorem ok :
    finalOK (runWide bank 1285 ⟨2963019570732300503630,2963021133607973569379,23875457611455,23875466154514,p0773,true⟩)
      2965326028942454782161 2965327592788449680713 23876312927527 23876321474682 = true := by decide +kernel

end Psi094.Range32.Chunks.C0773
