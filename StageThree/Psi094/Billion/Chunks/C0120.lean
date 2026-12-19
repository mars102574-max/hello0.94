import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0120

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (352321536, 354418688]. -/
theorem ok :
    checkFast (trim 354418688 ps) 1344 8
      387376958484998275541 387377502384380461316 21638448489678 21638452457504 p0120
      389686550976845963299 389687095980562201895 21644973798297 21644977770219 = true := by decide +kernel

end Psi094.Billion.Chunks.C0120
