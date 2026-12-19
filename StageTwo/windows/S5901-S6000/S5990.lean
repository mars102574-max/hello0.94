import Direct300.Schedule

namespace Direct300.S5990

def slice : Slice := ⟨20937351551, 20940688126, 69734431276, 69746075224, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208536 := by decide +kernel

def plan : Schedule 20937351551 20940688126 69734431276 69746075224 :=
  .leaf slice bounds.1

end Direct300.S5990
