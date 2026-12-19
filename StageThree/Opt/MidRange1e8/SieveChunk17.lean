import Opt.MidRange1e8.SieveInit

namespace Buthe.Opt.MidRange1e8.SieveChunk17
open Buthe.Opt.MidRange1e8.SieveKernel Buthe.Opt.MidRange1e8.SieveInit
set_option maxRecDepth 262144
set_option maxHeartbeats 0

def psiLoIn  : Nat := 78399139406557033852
def psiHiIn  : Nat := 78399391454428818917
def lgLoIn   : Nat := 19881865192922
def lgHiIn   : Nat := 19881868603692
def psiLoOut : Nat := 83012714152814334747
def psiHiOut : Nat := 83012974101112747546
def lgLoOut  : Nat := 19944711529463
def lgHiOut  : Nat := 19944714948425

/-- Pure-kernel verification of segment range `[272, 288)` covering `(71303168, 75497472]`. -/
theorem chunk_ok :
    checkSieveChunk1e8 ops_17 272 16
      psiLoIn psiHiIn lgLoIn lgHiIn pp_17
      psiLoOut psiHiOut lgLoOut lgHiOut = true := by
  decide +kernel

end Buthe.Opt.MidRange1e8.SieveChunk17
