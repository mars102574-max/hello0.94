import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0200

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (520093696, 522190848]. -/
theorem ok :
    checkFast (trim 522190848 ps) 1984 8
      571841788320853093236 571842412289839078139 22066669365960 22066673661466 p0200
      574143142490683353059 574143767377926451943 22071093963968 22071098263570 = true := by decide +kernel

end Psi094.Billion.Chunks.C0200
