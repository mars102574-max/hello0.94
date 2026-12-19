import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0464
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2046820352,2048917504]. -/
theorem ok :
    finalOK (runWide bank 976 ⟨2250505813536668057955,2250507099918160683692,23573036045276,23573043322671,p0464,true⟩)
      2252810286079097019306 2252811573297078625816 23574162015340 23574169296831 = true := by decide +kernel

end Psi094.Range32.Chunks.C0464
