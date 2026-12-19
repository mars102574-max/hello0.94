import Opt.MidRange1e8.SieveInit

namespace Buthe.Opt.MidRange1e8.SieveChunk01
open Buthe.Opt.MidRange1e8.SieveKernel Buthe.Opt.MidRange1e8.SieveInit
set_option maxRecDepth 262144
set_option maxHeartbeats 0

def psiLoIn  : Nat := 4611790666560211282
def psiHiIn  : Nat := 4611883291750229031
def lgLoIn   : Nat := 16766714331712
def lgHiIn   : Nat := 16766717439376
def psiLoOut : Nat := 9223066847469212002
def psiHiOut : Nat := 9223185327247869898
def lgLoOut  : Nat := 17528837698106
def lgHiOut  : Nat := 17528840838538

/-- Pure-kernel verification of segment range `[16, 32)` covering `(4194304, 8388608]`. -/
theorem chunk_ok :
    checkSieveChunk1e8 ops_01 16 16
      psiLoIn psiHiIn lgLoIn lgHiIn pp_01
      psiLoOut psiHiOut lgLoOut lgHiOut = true := by
  decide +kernel

end Buthe.Opt.MidRange1e8.SieveChunk01
