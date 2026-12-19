import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0913
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2988441600,2990538752]. -/
theorem ok :
    finalOK (runWide bank 1425 ⟨3285834950156978565083,3285836653858054695125,23989161194916,23989170311415,p0913,true⟩)
      3288135583619239249142 3288137288431697313331 23989932509118 23989941629713 = true := by decide +kernel

end Psi094.Range32.Chunks.C0913
