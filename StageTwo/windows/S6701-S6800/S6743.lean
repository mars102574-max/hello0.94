import Direct300.Schedule

namespace Direct300.S6743

def slice : Slice := ⟨23443220378, 23446539841, 78502325178, 78513969128, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207467 := by decide +kernel

def plan : Schedule 23443220378 23446539841 78502325178 78513969128 :=
  .leaf slice bounds.1

end Direct300.S6743
