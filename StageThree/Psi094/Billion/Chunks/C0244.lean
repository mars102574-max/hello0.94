import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0244

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (612368384, 614465536]. -/
theorem ok :
    checkFast (trim 614465536 ps) 2336 8
      673313280488679039865 673313945373308816388 22246247073128 22246251548858 p0244
      675618831290247162246 675619497094587022751 22250006088480 22250010568306 = true := by decide +kernel

end Psi094.Billion.Chunks.C0244
