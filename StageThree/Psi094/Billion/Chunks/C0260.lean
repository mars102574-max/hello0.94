import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0260

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (645922816, 648019968]. -/
theorem ok :
    checkFast (trim 648019968 ps) 2464 8
      710199920742363272149 710200600675585004146 22304901568105 22304906109371 p0260
      712507257133855007705 712507937999674239191 22308465626334 22308470171696 = true := by decide +kernel

end Psi094.Billion.Chunks.C0260
