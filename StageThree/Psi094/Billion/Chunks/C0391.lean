import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0391

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (920649728, 922746880]. -/
theorem ok :
    checkFast (trim 922746880 ps) 3512 8
      1012268542077571210769 1012269362316372084517 22694567814626 22694572892468 p0391
      1014571077839068920005 1014571899131922038626 22697069546821 22697074628759 = true := by decide +kernel

end Psi094.Billion.Chunks.C0391
