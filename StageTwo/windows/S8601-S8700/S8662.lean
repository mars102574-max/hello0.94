import Direct300.Schedule

namespace Direct300.S8662

def slice : Slice := ⟨29777551395, 29780835225, 100847064087, 100858708037, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205240 := by decide +kernel

def plan : Schedule 29777551395 29780835225 100847064087 100858708037 :=
  .leaf slice bounds.1

end Direct300.S8662
