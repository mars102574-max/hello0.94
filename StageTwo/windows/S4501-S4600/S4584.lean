import Direct300.Schedule

namespace Direct300.S4584

def slice : Slice := ⟨16219813504, 16223189382, 53363038410, 53374682361, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210993 := by decide +kernel

def plan : Schedule 16219813504 16223189382 53363038410 53374682361 :=
  .leaf slice bounds.1

end Direct300.S4584
