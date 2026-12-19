import Direct300.Schedule

namespace Direct300.S8248

def slice : Slice := ⟨28416624925, 28419915664, 96026469031, 96038112981, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205672 := by decide +kernel

def plan : Schedule 28416624925 28419915664 96026469031 96038112981 :=
  .leaf slice bounds.1

end Direct300.S8248
