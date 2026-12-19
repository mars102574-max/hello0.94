import Direct300.Schedule

namespace Direct300.S5572

def slice : Slice := ⟨19540484099, 19543831213, 64867260423, 64878904373, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209195 := by decide +kernel

def plan : Schedule 19540484099 19543831213 64867260423 64878904373 :=
  .leaf slice bounds.1

end Direct300.S5572
