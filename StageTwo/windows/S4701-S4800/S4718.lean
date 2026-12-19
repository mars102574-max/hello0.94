import Direct300.Schedule

namespace Direct300.S4718

def slice : Slice := ⟨16671895201, 16675266802, 54923327632, 54934971581, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210726 := by decide +kernel

def plan : Schedule 16671895201 16675266802 54923327632 54934971581 :=
  .leaf slice bounds.1

end Direct300.S4718
