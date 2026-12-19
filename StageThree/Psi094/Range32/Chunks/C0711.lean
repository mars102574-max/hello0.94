import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0711
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2564816896,2566914048]. -/
theorem ok :
    finalOK (runWide bank 1223 ⟨2820058944533402626755,2820060448357757457656,23821084852077,23821093141184,p0711,true⟩)
      2822370375702940168633 2822371880465848679923 23821983510837 23821991804040 = true := by decide +kernel

end Psi094.Range32.Chunks.C0711
