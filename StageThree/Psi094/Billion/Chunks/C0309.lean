import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0309

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (748683264, 750780416]. -/
theorem ok :
    checkFast (trim 750780416 ps) 2856 8
      823178980643522217866 823179708221619434323 22467228962517 22467233704487 p0309
      825483916617563087549 825484645102043218542 22470304519074 22470309265140 = true := by decide +kernel

end Psi094.Billion.Chunks.C0309
