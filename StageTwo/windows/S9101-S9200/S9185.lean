import Direct300.Schedule

namespace Direct300.S9185

def slice : Slice := ⟨31492822488, 31496098084, 106936849625, 106948493574, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204725 := by decide +kernel

def plan : Schedule 31492822488 31496098084 106936849625 106948493574 :=
  .leaf slice bounds.1

end Direct300.S9185
