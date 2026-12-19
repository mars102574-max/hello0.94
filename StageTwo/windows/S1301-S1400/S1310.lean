import Direct300.Schedule

namespace Direct300.S1310

def slice : Slice := ⟨4915354397, 4918927370, 15237503327, 15249148337, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 223311 := by decide +kernel

def plan : Schedule 4915354397 4918927370 15237503327 15249148337 :=
  .leaf slice bounds.1

end Direct300.S1310
