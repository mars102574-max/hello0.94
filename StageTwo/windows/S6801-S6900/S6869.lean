import Direct300.Schedule

namespace Direct300.S6869

def slice : Slice := ⟨23861305858, 23864622660, 79969462804, 79981106751, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207301 := by decide +kernel

def plan : Schedule 23861305858 23864622660 79969462804 79981106751 :=
  .leaf slice bounds.1

end Direct300.S6869
