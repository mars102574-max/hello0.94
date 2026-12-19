import Psi094.Range34.Data

namespace Psi094.Range34.Bounds
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Data Buthe.Opt.MidRange1e8.SieveKernel
theorem b0000to3072 : checkPPBounds 4294967296 10737418240 p0000to3072 = true := by decide +kernel
theorem b3072to6144 : checkPPBounds 10737418240 17179869184 p3072to6144 = true := by decide +kernel
theorem b0000to1536 : checkPPBounds 4294967296 7516192768 p0000to1536 = true := by decide +kernel
theorem b1536to3072 : checkPPBounds 7516192768 10737418240 p1536to3072 = true := by decide +kernel
theorem b0000to0768 : checkPPBounds 4294967296 5905580032 p0000to0768 = true := by decide +kernel
theorem b0768to1536 : checkPPBounds 5905580032 7516192768 p0768to1536 = true := by decide +kernel
theorem b1536to2304 : checkPPBounds 7516192768 9126805504 p1536to2304 = true := by decide +kernel
theorem b2304to3072 : checkPPBounds 9126805504 10737418240 p2304to3072 = true := by decide +kernel
theorem b3072to4608 : checkPPBounds 10737418240 13958643712 p3072to4608 = true := by decide +kernel
theorem b4608to6144 : checkPPBounds 13958643712 17179869184 p4608to6144 = true := by decide +kernel
theorem b3072to3840 : checkPPBounds 10737418240 12348030976 p3072to3840 = true := by decide +kernel
theorem b3840to4608 : checkPPBounds 12348030976 13958643712 p3840to4608 = true := by decide +kernel
theorem b4608to5376 : checkPPBounds 13958643712 15569256448 p4608to5376 = true := by decide +kernel
theorem b5376to6144 : checkPPBounds 15569256448 17179869184 p5376to6144 = true := by decide +kernel

end Psi094.Range34.Bounds
