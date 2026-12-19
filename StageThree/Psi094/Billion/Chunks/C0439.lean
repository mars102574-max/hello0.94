import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0439

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (1021313024, 1023410176]. -/
theorem ok :
    checkFast (trim 1023410176 ps) 3896 8
      1122951541125265302677 1122952425511953556266 22808658219181 22808663493631 p0439
      1125257096890141981403 1125257982708523862565 22810913626091 22810918904637 = true := by decide +kernel

end Psi094.Billion.Chunks.C0439
