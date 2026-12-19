import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0384

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (905969664, 908066816]. -/
theorem ok :
    checkFast (trim 908066816 ps) 3456 8
      996108205525913291917 996109016594382633251 22676894469765 22676899518935 p0384
      998418486626300608316 998419299140339606025 22679436692583 22679441745849 = true := by decide +kernel

end Psi094.Billion.Chunks.C0384
