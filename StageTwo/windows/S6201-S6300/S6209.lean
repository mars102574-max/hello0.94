import Direct300.Schedule

namespace Direct300.S6209

def slice : Slice := ⟨21667490171, 21670821539, 72284456193, 72296100144, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208211 := by decide +kernel

def plan : Schedule 21667490171 21670821539 72284456193 72296100144 :=
  .leaf slice bounds.1

end Direct300.S6209
