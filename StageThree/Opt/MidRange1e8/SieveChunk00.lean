import Opt.MidRange1e8.SieveInit

namespace Buthe.Opt.MidRange1e8.SieveChunk00
open Buthe.Opt.MidRange1e8.SieveKernel Buthe.Opt.MidRange1e8.SieveInit
set_option maxRecDepth 262144
set_option maxHeartbeats 0

def psiLoIn  : Nat := 18041352788533183
def psiHiIn  : Nat := 18041358421095196
def lgLoIn   : Nat := 10669727294133
def lgHiIn   : Nat := 10669730288984
def psiLoOut : Nat := 4611790666560211282
def psiHiOut : Nat := 4611883291750229031
def lgLoOut  : Nat := 16766714331712
def lgHiOut  : Nat := 16766717439376

/-- Pure-kernel verification of segment range `[0, 16)` covering `(0, 4194304]`. -/
theorem chunk_ok :
    checkSieveChunk1e8 ops_00 0 16
      psiLoIn psiHiIn lgLoIn lgHiIn pp_00
      psiLoOut psiHiOut lgLoOut lgHiOut = true := by
  decide +kernel

end Buthe.Opt.MidRange1e8.SieveChunk00
