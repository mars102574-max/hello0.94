import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0086
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1254096896,1256194048]. -/
theorem ok :
    finalOK (runWide bank 598 ⟨1378887246950313561801,1378888236820074380323,23034417018623,23034422747729,p0086,true⟩)
      1381188488288342695585 1381189478909900027876 23036254129122 23036259862324 = true := by decide +kernel

end Psi094.Range32.Chunks.C0086
