import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0204

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (528482304, 530579456]. -/
theorem ok :
    checkFast (trim 530579456 ps) 2016 8
      581065083391655724510 581065711062678621282 22084261918685 22084266230575 p0204
      583371919956045684572 583372548604491980596 22088616423541 22088620739527 = true := by decide +kernel

end Psi094.Billion.Chunks.C0204
