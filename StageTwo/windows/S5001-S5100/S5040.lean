import Direct300.Schedule

namespace Direct300.S5040

def slice : Slice := ⟨17755965606, 17759327448, 58672679341, 58684323290, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210116 := by decide +kernel

def plan : Schedule 17755965606 17759327448 58672679341 58684323290 :=
  .leaf slice bounds.1

end Direct300.S5040
