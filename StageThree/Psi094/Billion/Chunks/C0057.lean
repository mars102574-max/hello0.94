import Psi094.Billion.Data

namespace Psi094.Billion.Chunks.C0057

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (220200960, 222298112]. -/
theorem ok :
    checkSieveChunk1e8 (trim 222298112 ps) 840 8
      242108314865168310824 242108747478693721668 21121674162991 21121677872769 p0057
      244415286981101369671 244415722084117062150 21132096150134 21132099864008 = true := by decide +kernel

end Psi094.Billion.Chunks.C0057
