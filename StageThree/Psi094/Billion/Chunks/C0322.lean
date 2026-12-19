import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0322

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (775946240, 778043392]. -/
theorem ok :
    checkFast (trim 778043392 ps) 2960 8
      853148697593331991502 853149438627670045877 22506555415462 22506560210680 p0322
      855456167336486125207 855456909405473025204 22509523058259 22509527857573 = true := by decide +kernel

end Psi094.Billion.Chunks.C0322
