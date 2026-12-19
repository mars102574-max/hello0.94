import Direct300.Schedule

namespace Direct300.S1311

def slice : Slice := ⟨4918927370, 4922500216, 15249148337, 15260793346, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 223303 := by decide +kernel

def plan : Schedule 4918927370 4922500216 15249148337 15260793346 :=
  .leaf slice bounds.1

end Direct300.S1311
