import Opt.MidRange1e8.SieveInit

namespace Buthe.Opt.MidRange1e8.SieveChunk22
open Buthe.Opt.MidRange1e8.SieveKernel Buthe.Opt.MidRange1e8.SieveInit
set_option maxRecDepth 262144
set_option maxHeartbeats 0

def psiLoIn  : Nat := 101455149594146638556
def psiHiIn  : Nat := 101455437467615480658
def lgLoIn   : Nat := 20165351276038
def lgHiIn   : Nat := 20165354727768
def psiLoOut : Nat := 106067450459987960528
def psiHiOut : Nat := 106067744574472719097
def lgLoOut  : Nat := 20214226501751
def lgHiOut  : Nat := 20214229961673

/-- Pure-kernel verification of segment range `[352, 368)` covering `(92274688, 96468992]`. -/
theorem chunk_ok :
    checkSieveChunk1e8 ops_22 352 16
      psiLoIn psiHiIn lgLoIn lgHiIn pp_22
      psiLoOut psiHiOut lgLoOut lgHiOut = true := by
  decide +kernel

end Buthe.Opt.MidRange1e8.SieveChunk22
