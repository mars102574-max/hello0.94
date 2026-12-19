import Direct300.Schedule

namespace Direct300.S1828

def slice : Slice := ⟨6751210218, 6754728682, 21269618209, 21281263221, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 219904 := by decide +kernel

def plan : Schedule 6751210218 6754728682 21269618209 21281263221 :=
  .leaf slice bounds.1

end Direct300.S1828
