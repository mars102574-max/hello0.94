import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0450

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (1044381696, 1046478848]. -/
theorem ok :
    checkFast (trim 1046478848 ps) 3984 8
      1148320513981347216387 1148321415867090476719 22833216833928 22833222153434 p0450
      1150624816119307658965 1150625719745493294967 22835422472394 22835427795996 = true := by decide +kernel

end Psi094.Billion.Chunks.C0450
