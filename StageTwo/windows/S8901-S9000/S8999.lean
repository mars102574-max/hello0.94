import Direct300.Schedule

namespace Direct300.S8999

def slice : Slice := ⟨30883294412, 30886572876, 104771075037, 104782718985, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204904 := by decide +kernel

def plan : Schedule 30883294412 30886572876 104771075037 104782718985 :=
  .leaf slice bounds.1

end Direct300.S8999
