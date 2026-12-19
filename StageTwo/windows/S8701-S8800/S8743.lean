import Direct300.Schedule

namespace Direct300.S8743

def slice : Slice := ⟨30043489106, 30046771625, 101790223990, 101801867936, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 205158 := by decide +kernel

def plan : Schedule 30043489106 30046771625 101790223990 101801867936 :=
  .leaf slice bounds.1

end Direct300.S8743
