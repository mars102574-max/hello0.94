import Direct300.Schedule

namespace Direct300.S5991

def slice : Slice := ⟨20940688126, 20944024677, 69746075224, 69757719175, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208535 := by decide +kernel

def plan : Schedule 20940688126 20944024677 69746075224 69757719175 :=
  .leaf slice bounds.1

end Direct300.S5991
