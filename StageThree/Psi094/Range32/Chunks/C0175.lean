import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0175
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1440743424,1442840576]. -/
theorem ok :
    finalOK (runWide bank 687 ⟨1584102247003180849804,1584103304271649154724,23186966949533,23186973043183,p0175,true⟩)
      1586407087636043335140 1586408145665999944586 23188566237005 23188572334751 = true := by decide +kernel

end Psi094.Range32.Chunks.C0175
