import Opt.MidRange1e8.SieveInit

namespace Buthe.Opt.MidRange1e8.SieveChunk11
open Buthe.Opt.MidRange1e8.SieveKernel Buthe.Opt.MidRange1e8.SieveInit
set_option maxRecDepth 262144
set_option maxHeartbeats 0

def psiLoIn  : Nat := 50730386433067837937
def psiHiIn  : Nat := 50730602525210817391
def lgLoIn   : Nat := 19403227956851
def lgHiIn   : Nat := 19403231277509
def psiLoOut : Nat := 55341003015551572548
def psiHiOut : Nat := 55341225432705050722
def lgLoOut  : Nat := 19498897969396
def lgHiOut  : Nat := 19498901306438

/-- Pure-kernel verification of segment range `[176, 192)` covering `(46137344, 50331648]`. -/
theorem chunk_ok :
    checkSieveChunk1e8 ops_11 176 16
      psiLoIn psiHiIn lgLoIn lgHiIn pp_11
      psiLoOut psiHiOut lgLoOut lgHiOut = true := by
  decide +kernel

end Buthe.Opt.MidRange1e8.SieveChunk11
