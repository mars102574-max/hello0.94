import Direct300.Schedule

namespace Direct300.S6210

def slice : Slice := ⟨21670821539, 21674152883, 72296100144, 72307744092, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208209 := by decide +kernel

def plan : Schedule 21670821539 21674152883 72296100144 72307744092 :=
  .leaf slice bounds.1

end Direct300.S6210
