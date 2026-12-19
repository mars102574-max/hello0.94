import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0758
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2663383040,2665480192]. -/
theorem ok :
    finalOK (runWide bank 1270 ⟨2928424454609550536775,2928426003028877130879,23862547379623,23862555861242,p0758,true⟩)
      2930731491699554342016 2930733041050840126763 23863412793910 23863421279625 = true := by decide +kernel

end Psi094.Range32.Chunks.C0758
