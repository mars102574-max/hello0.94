import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0463
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2044723200,2046820352]. -/
theorem ok :
    finalOK (runWide bank 975 ⟨2248198528174638457043,2248199813730526801546,23571908920952,23571916194251,p0463,true⟩)
      2250505813536668057955 2250507099918160683692 23573036045276 23573043322671 = true := by decide +kernel

end Psi094.Range32.Chunks.C0463
