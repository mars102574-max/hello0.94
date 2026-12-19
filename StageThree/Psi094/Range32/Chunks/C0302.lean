import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0302
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1707081728,1709178880]. -/
theorem ok :
    finalOK (runWide bank 814 ⟨1876959002248935553978,1876960157709371080463,23373472548747,23373479162590,p0302,true⟩)
      1879264137202149047723 1879265293447607876274 23374822469360 23374829087299 = true := by decide +kernel

end Psi094.Range32.Chunks.C0302
