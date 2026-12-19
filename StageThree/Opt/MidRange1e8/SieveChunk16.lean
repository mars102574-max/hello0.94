import Opt.MidRange1e8.SieveInit

namespace Buthe.Opt.MidRange1e8.SieveChunk16
open Buthe.Opt.MidRange1e8.SieveKernel Buthe.Opt.MidRange1e8.SieveInit
set_option maxRecDepth 262144
set_option maxHeartbeats 0

def psiLoIn  : Nat := 73787134400942132646
def psiHiIn  : Nat := 73787378094845788860
def lgLoIn   : Nat := 19815207720415
def lgHiIn   : Nat := 19815211122993
def psiLoOut : Nat := 78399139406557033852
def psiHiOut : Nat := 78399391454428818917
def lgLoOut  : Nat := 19881865192922
def lgHiOut  : Nat := 19881868603692

/-- Pure-kernel verification of segment range `[256, 272)` covering `(67108864, 71303168]`. -/
theorem chunk_ok :
    checkSieveChunk1e8 ops_16 256 16
      psiLoIn psiHiIn lgLoIn lgHiIn pp_16
      psiLoOut psiHiOut lgLoOut lgHiOut = true := by
  decide +kernel

end Buthe.Opt.MidRange1e8.SieveChunk16
