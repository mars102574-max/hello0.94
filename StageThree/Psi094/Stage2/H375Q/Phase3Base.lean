import Psi094.Stage2.H375Q.C0
import Psi094.Stage2.H375Q.C1
import Psi094.Stage2.H375Q.C2
import Psi094.Stage2.H375Q.Core

namespace Generated.Psi094.Stage2.H375Q.Phase3
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Generated.Psi094.Stage2.H375Q
set_option maxRecDepth 262144
set_option maxHeartbeats 0

theorem link_init : sieveStateBeq (initSieveState cert.K halfDu96 beta96) C0.stIn_0 = true := by decide +kernel
theorem link_0_1 : sieveStateBeq C0.stOut_0.stripChunks C0.stIn_1 = true := by decide +kernel
theorem link_1_2 : sieveStateBeq C0.stOut_1.stripChunks C0.stIn_2 = true := by decide +kernel
theorem link_2_3 : sieveStateBeq C0.stOut_2.stripChunks C0.stIn_3 = true := by decide +kernel
theorem link_3_4 : sieveStateBeq C0.stOut_3.stripChunks C1.stIn_4 = true := by decide +kernel
theorem link_4_5 : sieveStateBeq C1.stOut_4.stripChunks C1.stIn_5 = true := by decide +kernel
theorem link_5_6 : sieveStateBeq C1.stOut_5.stripChunks C1.stIn_6 = true := by decide +kernel
theorem link_6_7 : sieveStateBeq C1.stOut_6.stripChunks C1.stIn_7 = true := by decide +kernel
theorem link_7_8 : sieveStateBeq C1.stOut_7.stripChunks C2.stIn_8 = true := by decide +kernel
theorem link_8_9 : sieveStateBeq C2.stOut_8.stripChunks C2.stIn_9 = true := by decide +kernel
theorem link_9_10 : sieveStateBeq C2.stOut_9.stripChunks C2.stIn_10 = true := by decide +kernel
theorem link_10_11 : sieveStateBeq C2.stOut_10.stripChunks C2.stIn_11 = true := by decide +kernel
theorem link_11_fin : sieveStateBeq C2.stOut_11.stripChunks C2.stFinIn = true := by decide +kernel

def acc0 : PackBundle40 := C0.stOut_0.pb
def acc1 : PackBundle40 := prependBundleChunks acc0 C0.stOut_1.pb
def acc2 : PackBundle40 := prependBundleChunks acc1 C0.stOut_2.pb
def acc3 : PackBundle40 := prependBundleChunks acc2 C0.stOut_3.pb
def acc4 : PackBundle40 := prependBundleChunks acc3 C1.stOut_4.pb
def acc5 : PackBundle40 := prependBundleChunks acc4 C1.stOut_5.pb
def acc6 : PackBundle40 := prependBundleChunks acc5 C1.stOut_6.pb
def acc7 : PackBundle40 := prependBundleChunks acc6 C1.stOut_7.pb
def acc8 : PackBundle40 := prependBundleChunks acc7 C2.stOut_8.pb
def acc9 : PackBundle40 := prependBundleChunks acc8 C2.stOut_9.pb
def acc10 : PackBundle40 := prependBundleChunks acc9 C2.stOut_10.pb
def acc11 : PackBundle40 := prependBundleChunks acc10 C2.stOut_11.pb
def fullPb : PackBundle40 := prependBundleChunks acc11 C2.pbFinOut
end Generated.Psi094.Stage2.H375Q.Phase3
