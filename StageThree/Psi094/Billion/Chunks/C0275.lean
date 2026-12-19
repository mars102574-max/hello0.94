import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0275

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (677380096, 679477248]. -/
theorem ok :
    checkFast (trim 679477248 ps) 2584 8
      744785233042670811003 744785927178930875754 22357186104783 22357190707489 p0275
      747094335809652445138 747095030863766533466 22360584904583 22360589511385 = true := by decide +kernel

end Psi094.Billion.Chunks.C0275
