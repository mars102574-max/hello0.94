import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0328

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (788529152, 790626304]. -/
theorem ok :
    checkFast (trim 790626304 ps) 3008 8
      866987136764410024195 866987884011276613849 22524242300313 22524247120107 p0328
      869303116519095199498 869303864985774657712 22527162649799 22527167473689 = true := by decide +kernel

end Psi094.Billion.Chunks.C0328
