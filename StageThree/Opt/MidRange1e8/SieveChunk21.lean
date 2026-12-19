import Opt.MidRange1e8.SieveInit

namespace Buthe.Opt.MidRange1e8.SieveChunk21
open Buthe.Opt.MidRange1e8.SieveKernel Buthe.Opt.MidRange1e8.SieveInit
set_option maxRecDepth 262144
set_option maxHeartbeats 0

def psiLoIn  : Nat := 96844487964316856025
def psiHiIn  : Nat := 96844769331158646862
def lgLoIn   : Nat := 20114201982028
def lgHiIn   : Nat := 20114205425566
def psiLoOut : Nat := 101455149594146638556
def psiHiOut : Nat := 101455437467615480658
def lgLoOut  : Nat := 20165351276038
def lgHiOut  : Nat := 20165354727768

/-- Pure-kernel verification of segment range `[336, 352)` covering `(88080384, 92274688]`. -/
theorem chunk_ok :
    checkSieveChunk1e8 ops_21 336 16
      psiLoIn psiHiIn lgLoIn lgHiIn pp_21
      psiLoOut psiHiOut lgLoOut lgHiOut = true := by
  decide +kernel

end Buthe.Opt.MidRange1e8.SieveChunk21
