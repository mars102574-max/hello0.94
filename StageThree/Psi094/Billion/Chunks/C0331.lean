import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0331

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (794820608, 796917760]. -/
theorem ok :
    checkFast (trim 796917760 ps) 3032 8
      873910617317524627897 873911367719270119948 22532980181457 22532985013539 p0331
      876219201853735591720 876219953339523712638 22535877445071 22535882281249 = true := by decide +kernel

end Psi094.Billion.Chunks.C0331
