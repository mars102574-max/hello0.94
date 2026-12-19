import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0340

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (813694976, 815792128]. -/
theorem ok :
    checkFast (trim 815792128 ps) 3104 8
      894670360296116821634 894671120144659260506 22558784749913 22558789618859 p0340
      896978079805294862408 896978840894122062073 22561614895163 22561619768205 = true := by decide +kernel

end Psi094.Billion.Chunks.C0340
