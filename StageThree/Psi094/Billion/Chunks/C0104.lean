import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0104

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (318767104, 320864256]. -/
theorem ok :
    checkFast (trim 320864256 ps) 1216 8
      350489591141814826931 350490116823452643506 21528405595914 21528409498204 p0104
      352795024188993407727 352795551042626043874 21535615532057 21535619438443 = true := by decide +kernel

end Psi094.Billion.Chunks.C0104
