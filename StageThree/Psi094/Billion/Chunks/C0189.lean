import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0189

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (497025024, 499122176]. -/
theorem ok :
    checkFast (trim 499122176 ps) 1896 8
      546493805557694131646 546494419219463011035 22016786079458 22016790329908 p0189
      548798280229955539335 548798894819313139359 22021415606679 22021419861225 = true := by decide +kernel

end Psi094.Billion.Chunks.C0189
