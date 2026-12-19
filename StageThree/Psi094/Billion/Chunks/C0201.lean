import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0201

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (522190848, 524288000]. -/
theorem ok :
    checkFast (trim 524288000 ps) 1992 8
      574143142490683353059 574143767377926451943 22071093963968 22071098263570 p0201
      576450033647171017612 576450659467364593642 22075500827968 22075505131666 = true := by decide +kernel

end Psi094.Billion.Chunks.C0201
