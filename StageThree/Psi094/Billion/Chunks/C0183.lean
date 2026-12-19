import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0183

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (484442112, 486539264]. -/
theorem ok :
    checkFast (trim 486539264 ps) 1848 8
      532657529869298646881 532658137818275626811 21988591940660 21988596166534 p0183
      534963568699001543973 534964177600987863959 21993341456558 21993345686528 = true := by decide +kernel

end Psi094.Billion.Chunks.C0183
