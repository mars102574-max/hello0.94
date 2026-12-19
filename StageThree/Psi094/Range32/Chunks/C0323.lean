import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0323
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1751121920,1753219072]. -/
theorem ok :
    finalOK (runWide bank 835 ⟨1925378037436004754933,1925379209444916486023,23401478566816,23401485266675,p0323,true⟩)
      1927685546499115599191 1927686719300434429147 23402794557552 23402801261507 = true := by decide +kernel

end Psi094.Range32.Chunks.C0323
