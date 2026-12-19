import Direct300.Schedule

namespace Direct300.S0428

def slice : Slice := ⟨1698023750, 1701787963, 4976593505, 4988225473, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 235264 := by decide +kernel

def plan : Schedule 1698023750 1701787963 4976593505 4988225473 :=
  .leaf slice bounds.1

end Direct300.S0428
