import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0339

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (811597824, 813694976]. -/
theorem ok :
    checkFast (trim 813694976 ps) 3096 8
      892367140502842917563 892367899242120556300 22555947301059 22555952165909 p0339
      894670360296116821634 894671120144659260506 22558784749913 22558789618859 = true := by decide +kernel

end Psi094.Billion.Chunks.C0339
