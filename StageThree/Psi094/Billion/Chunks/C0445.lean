import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0445

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (1033895936, 1035993088]. -/
theorem ok :
    checkFast (trim 1035993088 ps) 3944 8
      1136783194818540313726 1136784088820601172677 22822121780877 22822127079903 p0445
      1139088672128243727547 1139089567596537628302 22824349766322 22824355069444 = true := by decide +kernel

end Psi094.Billion.Chunks.C0445
