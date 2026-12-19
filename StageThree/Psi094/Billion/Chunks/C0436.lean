import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0436

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (1015021568, 1017118720]. -/
theorem ok :
    checkFast (trim 1017118720 ps) 3872 8
      1116032778553970592798 1116033659565254743985 22801864105927 22801869368089 p0436
      1118339996949361401770 1118340879377775070614 22804133478252 22804138744510 = true := by decide +kernel

end Psi094.Billion.Chunks.C0436
