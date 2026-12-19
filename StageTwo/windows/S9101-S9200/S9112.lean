import Direct300.Schedule

namespace Direct300.S9112

def slice : Slice := ⟨31253662667, 31256939381, 106086841320, 106098485268, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204795 := by decide +kernel

def plan : Schedule 31253662667 31256939381 106086841320 106098485268 :=
  .leaf slice bounds.1

end Direct300.S9112
