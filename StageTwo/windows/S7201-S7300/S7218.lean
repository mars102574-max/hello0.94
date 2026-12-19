import Direct300.Schedule

namespace Direct300.S7218

def slice : Slice := ⟨25017623461, 25020933164, 84033201145, 84044845095, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206857 := by decide +kernel

def plan : Schedule 25017623461 25020933164 84033201145 84044845095 :=
  .leaf slice bounds.1

end Direct300.S7218
