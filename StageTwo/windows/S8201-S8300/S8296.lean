import Direct300.Schedule

namespace Direct300.S8296

def slice : Slice := ⟨28574561097, 28577851016, 96585378604, 96597022553, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205620 := by decide +kernel

def plan : Schedule 28574561097 28577851016 96585378604 96597022553 :=
  .leaf slice bounds.1

end Direct300.S8296
