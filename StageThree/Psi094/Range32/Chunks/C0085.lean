import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0085
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1251999744,1254096896]. -/
theorem ok :
    finalOK (runWide bank 597 ⟨1376579555466264253311,1376580544582172111085,23032576833445,23032582558455,p0085,true⟩)
      1378887246950313561801 1378888236820074380323 23034417018623 23034422747729 = true := by decide +kernel

end Psi094.Range32.Chunks.C0085
