import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0934
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (3032481792,3034578944]. -/
theorem ok :
    finalOK (runWide bank 1446 ⟨3334230769733350702575,3334232495414761203609,24005246243103,24005255445618,p0934,true⟩)
      3336538814591731013512 3336540541347572767573 24006006359468 24006015566079 = true := by decide +kernel

end Psi094.Range32.Chunks.C0934
