import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0481
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2082471936,2084569088]. -/
theorem ok :
    finalOK (runWide bank 993 ⟨2289698241759416627317,2289699542327491917404,23592022463335,23592029810362,p0481,true⟩)
      2292003413237948428695 2292004714636225327116 23593129166622 23593136517745 = true := by decide +kernel

end Psi094.Range32.Chunks.C0481
