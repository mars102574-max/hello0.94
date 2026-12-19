import Direct300.Schedule

namespace Direct300.S7255

def slice : Slice := ⟨25140069288, 25143378260, 84464027274, 84475671224, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206811 := by decide +kernel

def plan : Schedule 25140069288 25143378260 84464027274 84475671224 :=
  .leaf slice bounds.1

end Direct300.S7255
