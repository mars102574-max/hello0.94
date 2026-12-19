import Direct300.Schedule

namespace Direct300.S4583

def slice : Slice := ⟨16216437594, 16219813504, 53351394459, 53363038410, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210995 := by decide +kernel

def plan : Schedule 16216437594 16219813504 53351394459 53363038410 :=
  .leaf slice bounds.1

end Direct300.S4583
