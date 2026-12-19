import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0102

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (314572800, 316669952]. -/
theorem ok :
    checkFast (trim 316669952 ps) 1200 8
      345882252964282815281 345882776285498044808 21513842319179 21513846213277 p0102
      348185561245379766322 348186085747413764770 21521148068763 21521151966957 = true := by decide +kernel

end Psi094.Billion.Chunks.C0102
