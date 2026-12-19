import Direct300.Schedule

namespace Direct300.S8009

def slice : Slice := ⟨27629641535, 27632936436, 93243565124, 93255209073, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205932 := by decide +kernel

def plan : Schedule 27629641535 27632936436 93243565124 93255209073 :=
  .leaf slice bounds.1

end Direct300.S8009
