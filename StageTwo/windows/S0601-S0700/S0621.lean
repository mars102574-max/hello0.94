import Direct300.Schedule

namespace Direct300.S0621

def slice : Slice := ⟨2417625752, 2421322755, 7221563640, 7233195612, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 231063 := by decide +kernel

def plan : Schedule 2417625752 2421322755 7221563640 7233195612 :=
  .leaf slice bounds.1

end Direct300.S0621
