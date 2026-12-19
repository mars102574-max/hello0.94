import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0132

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (377487360, 379584512]. -/
theorem ok :
    checkFast (trim 379584512 ps) 1440 8
      415050147659487983284 415050704563581734673 21714306929343 21714310946321 p0132
      417361220961054430762 417361778928561283406 21720398419629 21720402440703 = true := by decide +kernel

end Psi094.Billion.Chunks.C0132
