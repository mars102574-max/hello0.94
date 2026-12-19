import Direct300.Schedule

namespace Direct300.S6522

def slice : Slice := ⟨22709089712, 22712413973, 75929012359, 75940656309, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207767 := by decide +kernel

def plan : Schedule 22709089712 22712413973 75929012359 75940656309 :=
  .leaf slice bounds.1

end Direct300.S6522
