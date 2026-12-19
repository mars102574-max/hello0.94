import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0480
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2080374784,2082471936]. -/
theorem ok :
    finalOK (runWide bank 992 ⟨2287391483639413109067,2287392783369487372700,23590914644971,23590921987902,p0480,true⟩)
      2289698241759416627317 2289699542327491917404 23592022463335 23592029810362 = true := by decide +kernel

end Psi094.Range32.Chunks.C0480
