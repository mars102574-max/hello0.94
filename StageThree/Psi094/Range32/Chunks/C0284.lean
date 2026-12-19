import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0284
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1669332992,1671430144]. -/
theorem ok :
    finalOK (runWide bank 796 ⟨1835447717188785574610,1835448858540261931000,23348886202332,23348892742447,p0284,true⟩)
      1837752588839415789989 1837753730972829227964 23350266629711 23350273173922 = true := by decide +kernel

end Psi094.Range32.Chunks.C0284
