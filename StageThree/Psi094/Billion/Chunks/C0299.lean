import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0299

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (727711744, 729808896]. -/
theorem ok :
    checkFast (trim 729808896 ps) 2776 8
      800135175691145996143 800135893447760088008 22435990758849 22435995459859 p0299
      802434016997836534572 802434735746158394851 22439154821064 22439159526170 = true := by decide +kernel

end Psi094.Billion.Chunks.C0299
