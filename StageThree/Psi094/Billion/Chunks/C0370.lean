import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0370

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (876609536, 878706688]. -/
theorem ok :
    checkFast (trim 878706688 ps) 3344 8
      963841027601781228575 963841822378917167375 22640672010404 22640677002230 p0370
      966144011737397026988 966144807752954853170 22643299278005 22643304273927 = true := by decide +kernel

end Psi094.Billion.Chunks.C0370
