import Direct300.Schedule

namespace Direct300.S8096

def slice : Slice := ⟨27916231974, 27919525345, 94256588722, 94268232672, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205836 := by decide +kernel

def plan : Schedule 27916231974 27919525345 94256588722 94268232672 :=
  .leaf slice bounds.1

end Direct300.S8096
