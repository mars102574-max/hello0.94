import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0245
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1587544064,1589641216]. -/
theorem ok :
    finalOK (runWide bank 757 ⟨1745529320199519457442,1745530431237840489021,23293651275617,23293657655988,p0245,true⟩)
      1747837024124602667703 1747838135938031944816 23295102774700 23295109159167 = true := by decide +kernel

end Psi094.Range32.Chunks.C0245
