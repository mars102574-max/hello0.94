import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0320

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (771751936, 773849088]. -/
theorem ok :
    checkFast (trim 773849088 ps) 2944 8
      848540078246489827730 848540817052175914541 22500595991640 22500600778666 p0320
      850844471641944424903 850845211625466664690 22503579741119 22503584532241 = true := by decide +kernel

end Psi094.Billion.Chunks.C0320
