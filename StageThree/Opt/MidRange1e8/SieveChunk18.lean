import Opt.MidRange1e8.SieveInit

namespace Buthe.Opt.MidRange1e8.SieveChunk18
open Buthe.Opt.MidRange1e8.SieveKernel Buthe.Opt.MidRange1e8.SieveInit
set_option maxRecDepth 262144
set_option maxHeartbeats 0

def psiLoIn  : Nat := 83012714152814334747
def psiHiIn  : Nat := 83012974101112747546
def lgLoIn   : Nat := 19944711529463
def lgHiIn   : Nat := 19944714948425
def psiLoOut : Nat := 87620551171826344615
def psiHiOut : Nat := 87620818605595235960
def lgLoOut  : Nat := 20004159063829
def lgHiOut  : Nat := 20004162490983

/-- Pure-kernel verification of segment range `[288, 304)` covering `(75497472, 79691776]`. -/
theorem chunk_ok :
    checkSieveChunk1e8 ops_18 288 16
      psiLoIn psiHiIn lgLoIn lgHiIn pp_18
      psiLoOut psiHiOut lgLoOut lgHiOut = true := by
  decide +kernel

end Buthe.Opt.MidRange1e8.SieveChunk18
