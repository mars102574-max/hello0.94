import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0188

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (494927872, 497025024]. -/
theorem ok :
    checkFast (trim 497025024 ps) 1888 8
      544184466825198245931 544185079528381734450 22012136976909 22012141223263 p0188
      546493805557694131646 546494419219463011035 22016786079458 22016790329908 = true := by decide +kernel

end Psi094.Billion.Chunks.C0188
