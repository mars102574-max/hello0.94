import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0245

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (614465536, 616562688]. -/
theorem ok :
    checkFast (trim 616562688 ps) 2344 8
      675618831290247162246 675619497094587022751 22250006088480 22250010568306 p0245
      677925371793985530994 677926038518849232444 22253752296194 22253756780116 = true := by decide +kernel

end Psi094.Billion.Chunks.C0245
