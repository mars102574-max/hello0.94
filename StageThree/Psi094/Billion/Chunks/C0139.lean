import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0139

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (392167424, 394264576]. -/
theorem ok :
    checkFast (trim 394264576 ps) 1496 8
      431196174928111306166 431196739215834694016 21756255224843 21756259270493 p0139
      433501100328156930976 433501665663479644796 21762119299133 21762123348879 = true := by decide +kernel

end Psi094.Billion.Chunks.C0139
