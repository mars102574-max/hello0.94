import Direct300.Schedule

namespace Direct300.S4448

def slice : Slice := ⟨15760388859, 15763769218, 51779461288, 51791105239, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 211273 := by decide +kernel

def plan : Schedule 15760388859 15763769218 51779461288 51791105239 :=
  .leaf slice bounds.1

end Direct300.S4448
