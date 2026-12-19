import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0243

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (610271232, 612368384]. -/
theorem ok :
    checkFast (trim 612368384 ps) 2328 8
      671006651385484582816 671007315387404758497 22242475162281 22242479633915 p0243
      673313280488679039865 673313945373308816388 22246247073128 22246251548858 = true := by decide +kernel

end Psi094.Billion.Chunks.C0243
