import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0333
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1772093440,1774190592]. -/
theorem ok :
    finalOK (runWide bank 845 ⟨1948438239851524057070,1948439419789607233395,23414568127575,23414574868394,p0333,true⟩)
      1950739943980110779363 1950741124707654578960 23415868553629 23415875298544 = true := by decide +kernel

end Psi094.Range32.Chunks.C0333
