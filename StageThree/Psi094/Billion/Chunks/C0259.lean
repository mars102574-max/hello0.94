import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0259

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (643825664, 645922816]. -/
theorem ok :
    checkFast (trim 645922816 ps) 2456 8
      707895707630423633584 707896386658197405662 22301325919387 22301330456557 p0259
      710199920742363272149 710200600675585004146 22304901568105 22304906109371 = true := by decide +kernel

end Psi094.Billion.Chunks.C0259
