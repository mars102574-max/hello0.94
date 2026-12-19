import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0128

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (369098752, 371195904]. -/
theorem ok :
    checkFast (trim 371195904 ps) 1408 8
      405823115997313804887 405823668618010509973 21689597770988 21689601771582 p0128
      408124582566221932650 408125136258483793462 21695827313578 21695831318268 = true := by decide +kernel

end Psi094.Billion.Chunks.C0128
