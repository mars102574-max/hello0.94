import Direct300.Schedule

namespace Direct300.S9237

def slice : Slice := ⟨31663133293, 31666408098, 107542334997, 107553978945, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204676 := by decide +kernel

def plan : Schedule 31663133293 31666408098 107542334997 107553978945 :=
  .leaf slice bounds.1

end Direct300.S9237
