import Direct300.Schedule

namespace Direct300.S5811

def slice : Slice := ⟨20339709688, 20343050675, 67650164332, 67661808282, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208812 := by decide +kernel

def plan : Schedule 20339709688 20343050675 67650164332 67661808282 :=
  .leaf slice bounds.1

end Direct300.S5811
