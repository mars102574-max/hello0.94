import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0332

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (796917760, 799014912]. -/
theorem ok :
    checkFast (trim 799014912 ps) 3040 8
      876219201853735591720 876219953339523712638 22535877445071 22535882281249 p0332
      878531463246030606128 878532215517727453671 22538767094294 22538771934568 = true := by decide +kernel

end Psi094.Billion.Chunks.C0332
