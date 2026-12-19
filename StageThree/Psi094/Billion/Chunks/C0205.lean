import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0205

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (530579456, 532676608]. -/
theorem ok :
    checkFast (trim 532676608 ps) 2024 8
      583371919956045684572 583372548604491980596 22088616423541 22088620739527 p0205
      585674939694066857485 585675569287103288957 22092953750741 22092958070823 = true := by decide +kernel

end Psi094.Billion.Chunks.C0205
