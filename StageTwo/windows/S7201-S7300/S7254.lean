import Direct300.Schedule

namespace Direct300.S7254

def slice : Slice := ⟨25136760296, 25140069288, 84452383323, 84464027274, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206812 := by decide +kernel

def plan : Schedule 25136760296 25140069288 84452383323 84464027274 :=
  .leaf slice bounds.1

end Direct300.S7254
