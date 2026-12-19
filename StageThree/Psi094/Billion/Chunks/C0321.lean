import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0321

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (773849088, 775946240]. -/
theorem ok :
    checkFast (trim 775946240 ps) 2952 8
      850844471641944424903 850845211625466664690 22503579741119 22503584532241 p0321
      853148697593331991502 853149438627670045877 22506555415462 22506560210680 = true := by decide +kernel

end Psi094.Billion.Chunks.C0321
