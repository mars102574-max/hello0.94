import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0479
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2078277632,2080374784]. -/
theorem ok :
    finalOK (runWide bank 991 ⟨2285082412058476159427,2285083710951113207823,23589805709289,23589813048124,p0479,true⟩)
      2287391483639413109067 2287392783369487372700 23590914644971 23590921987902 = true := by decide +kernel

end Psi094.Range32.Chunks.C0479
