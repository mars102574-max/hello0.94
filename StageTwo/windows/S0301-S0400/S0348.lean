import Direct300.Schedule

namespace Direct300.S0348

def slice : Slice := ⟨1394890087, 1398702015, 4044507916, 4056168183, 11660267⟩

theorem bounds : slice.Valid ∧ slice.pages = 238246 := by decide +kernel

def plan : Schedule 1394890087 1398702015 4044507916 4056168183 :=
  .leaf slice bounds.1

end Direct300.S0348
