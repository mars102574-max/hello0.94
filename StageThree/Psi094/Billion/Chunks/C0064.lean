import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0064

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (234881024, 236978176]. -/
theorem ok :
    checkFast (trim 236978176 ps) 896 8
      258249010061298753077 258249460308952560300 21192635003056 21192638741506 p0064
      260558073739596894087 260558526886206265723 21202408501989 21202412244535 = true := by decide +kernel

end Psi094.Billion.Chunks.C0064
