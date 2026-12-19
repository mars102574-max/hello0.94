import Psi094.Range34.BookSound
import Psi094.Range34.Init
import Psi094.Range34.Bounds.Root

namespace Psi094.Range34
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Data Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveSound

theorem primes_ok : OddPrimesGood stop ps := (checkBook_sound Init.book_ok).1
theorem h0000to6144 : PPValidRange 4294967296 17179869184 p0000to6144 := (checkBook_sound Init.book_ok).2

private theorem split0000to6144 : PPValidRange 4294967296 10737418240 p0000to3072 ∧ PPValidRange 10737418240 17179869184 p3072to6144 :=
  ppValidRange_split (by decide) (by decide) h0000to6144 Bounds.b0000to3072 Bounds.b3072to6144
theorem h0000to3072 : PPValidRange 4294967296 10737418240 p0000to3072 := split0000to6144.1
theorem h3072to6144 : PPValidRange 10737418240 17179869184 p3072to6144 := split0000to6144.2
private theorem split0000to3072 : PPValidRange 4294967296 7516192768 p0000to1536 ∧ PPValidRange 7516192768 10737418240 p1536to3072 :=
  ppValidRange_split (by decide) (by decide) h0000to3072 Bounds.b0000to1536 Bounds.b1536to3072
theorem h0000to1536 : PPValidRange 4294967296 7516192768 p0000to1536 := split0000to3072.1
theorem h1536to3072 : PPValidRange 7516192768 10737418240 p1536to3072 := split0000to3072.2
private theorem split0000to1536 : PPValidRange 4294967296 5905580032 p0000to0768 ∧ PPValidRange 5905580032 7516192768 p0768to1536 :=
  ppValidRange_split (by decide) (by decide) h0000to1536 Bounds.b0000to0768 Bounds.b0768to1536
theorem h0000to0768 : PPValidRange 4294967296 5905580032 p0000to0768 := split0000to1536.1
theorem h0768to1536 : PPValidRange 5905580032 7516192768 p0768to1536 := split0000to1536.2
private theorem split1536to3072 : PPValidRange 7516192768 9126805504 p1536to2304 ∧ PPValidRange 9126805504 10737418240 p2304to3072 :=
  ppValidRange_split (by decide) (by decide) h1536to3072 Bounds.b1536to2304 Bounds.b2304to3072
theorem h1536to2304 : PPValidRange 7516192768 9126805504 p1536to2304 := split1536to3072.1
theorem h2304to3072 : PPValidRange 9126805504 10737418240 p2304to3072 := split1536to3072.2
private theorem split3072to6144 : PPValidRange 10737418240 13958643712 p3072to4608 ∧ PPValidRange 13958643712 17179869184 p4608to6144 :=
  ppValidRange_split (by decide) (by decide) h3072to6144 Bounds.b3072to4608 Bounds.b4608to6144
theorem h3072to4608 : PPValidRange 10737418240 13958643712 p3072to4608 := split3072to6144.1
theorem h4608to6144 : PPValidRange 13958643712 17179869184 p4608to6144 := split3072to6144.2
private theorem split3072to4608 : PPValidRange 10737418240 12348030976 p3072to3840 ∧ PPValidRange 12348030976 13958643712 p3840to4608 :=
  ppValidRange_split (by decide) (by decide) h3072to4608 Bounds.b3072to3840 Bounds.b3840to4608
theorem h3072to3840 : PPValidRange 10737418240 12348030976 p3072to3840 := split3072to4608.1
theorem h3840to4608 : PPValidRange 12348030976 13958643712 p3840to4608 := split3072to4608.2
private theorem split4608to6144 : PPValidRange 13958643712 15569256448 p4608to5376 ∧ PPValidRange 15569256448 17179869184 p5376to6144 :=
  ppValidRange_split (by decide) (by decide) h4608to6144 Bounds.b4608to5376 Bounds.b5376to6144
theorem h4608to5376 : PPValidRange 13958643712 15569256448 p4608to5376 := split4608to6144.1
theorem h5376to6144 : PPValidRange 15569256448 17179869184 p5376to6144 := split4608to6144.2

#print axioms h5376to6144
end Psi094.Range34
