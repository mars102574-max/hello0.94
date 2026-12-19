import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0398
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1908408320,1910505472]. -/
theorem ok :
    finalOK (runWide bank 910 ⟨2098311279947639287079,2098312512003560484829,23496050583636,23496057590695,p0398,true⟩)
      2100616313506079600835 2100617546368676499568 23497258172871 23497265184026 = true := by decide +kernel

end Psi094.Range32.Chunks.C0398
