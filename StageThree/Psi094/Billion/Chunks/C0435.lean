import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0435

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (1012924416, 1015021568]. -/
theorem ok :
    checkFast (trim 1015021568 ps) 3864 8
      1113726382501189525226 1113727262100700265777 22799590039946 22799595298012 p0435
      1116032778553970592798 1116033659565254743985 22801864105927 22801869368089 = true := by decide +kernel

end Psi094.Billion.Chunks.C0435
