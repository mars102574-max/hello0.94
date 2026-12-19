import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0271

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (668991488, 671088640]. -/
theorem ok :
    checkFast (trim 671088640 ps) 2552 8
      735568100438287182854 735568790655035034596 22343484857895 22343489444217 p0271
      737875913252338152148 737876604414282616037 22346926209225 22346930799643 = true := by decide +kernel

end Psi094.Billion.Chunks.C0271
