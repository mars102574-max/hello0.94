import Direct300.Schedule

namespace Direct300.S8178

def slice : Slice := ⟨28186230481, 28189522425, 95211392574, 95223036523, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205747 := by decide +kernel

def plan : Schedule 28186230481 28189522425 95211392574 95223036523 :=
  .leaf slice bounds.1

end Direct300.S8178
