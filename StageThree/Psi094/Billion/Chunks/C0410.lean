import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0410

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (960495616, 962592768]. -/
theorem ok :
    checkFast (trim 962592768 ps) 3664 8
      1056078038296435160026 1056078882984098914052 22741153833738 22741158989404 p0410
      1058382043160760662775 1058382888957898615520 22743551895057 22743557054819 = true := by decide +kernel

end Psi094.Billion.Chunks.C0410
