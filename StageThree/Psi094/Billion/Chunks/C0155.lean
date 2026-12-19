import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0155

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (425721856, 427819008]. -/
theorem ok :
    checkFast (trim 427819008 ps) 1624 8
      468091093969115497742 468091674647290015681 21846522197096 21846526308282 p0155
      470393609063834419570 470394190736568431252 21851925211622 21851929326904 = true := by decide +kernel

end Psi094.Billion.Chunks.C0155
