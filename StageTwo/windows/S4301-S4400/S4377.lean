import Direct300.Schedule

namespace Direct300.S4377

def slice : Slice := ⟨15520297264, 15523680022, 50952740884, 50964384833, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 211423 := by decide +kernel

def plan : Schedule 15520297264 15523680022 50952740884 50964384833 :=
  .leaf slice bounds.1

end Direct300.S4377
