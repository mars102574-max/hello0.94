import Direct300.Schedule

namespace Direct300.S6366

def slice : Slice := ⟨22190231864, 22193559620, 74112556250, 74124200200, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207985 := by decide +kernel

def plan : Schedule 22190231864 22193559620 74112556250 74124200200 :=
  .leaf slice bounds.1

end Direct300.S6366
