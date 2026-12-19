import Psi094.EM.G16196.C0
import Psi094.EM.G16196.Core

namespace Generated.Psi094.EM.G16196.Phase3
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Generated.Psi094.EM.G16196
set_option maxRecDepth 262144
set_option maxHeartbeats 0

theorem link_init : sieveStateBeq (initSieveState cert.K halfDu96 beta96) C0.stIn_0 = true := by decide +kernel
theorem link_0_1 : sieveStateBeq C0.stOut_0.stripChunks C0.stIn_1 = true := by decide +kernel
theorem link_1_2 : sieveStateBeq C0.stOut_1.stripChunks C0.stIn_2 = true := by decide +kernel
theorem link_2_3 : sieveStateBeq C0.stOut_2.stripChunks C0.stIn_3 = true := by decide +kernel
theorem link_3_fin : sieveStateBeq C0.stOut_3.stripChunks C0.stFinIn = true := by decide +kernel

def acc0 : PackBundle40 := C0.stOut_0.pb
def acc1 : PackBundle40 := prependBundleChunks acc0 C0.stOut_1.pb
def acc2 : PackBundle40 := prependBundleChunks acc1 C0.stOut_2.pb
def acc3 : PackBundle40 := prependBundleChunks acc2 C0.stOut_3.pb
def fullPb : PackBundle40 := prependBundleChunks acc3 C0.pbFinOut
end Generated.Psi094.EM.G16196.Phase3
