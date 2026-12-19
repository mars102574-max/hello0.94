import Direct300.Schedule

namespace Direct300.S7330

def slice : Slice := ⟨25388187709, 25391495211, 85337323479, 85348967426, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206719 := by decide +kernel

def plan : Schedule 25388187709 25391495211 85337323479 85348967426 :=
  .leaf slice bounds.1

end Direct300.S7330
