import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0182

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (482344960, 484442112]. -/
theorem ok :
    checkFast (trim 484442112 ps) 1840 8
      530350539163493303167 530351146165400755164 21983821819336 21983826041114 p0182
      532657529869298646881 532658137818275626811 21988591940660 21988596166534 = true := by decide +kernel

end Psi094.Billion.Chunks.C0182
