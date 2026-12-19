import Direct300.Schedule

namespace Direct300.S5985

def slice : Slice := ⟨20920668312, 20924005008, 69676211529, 69687855478, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208544 := by decide +kernel

def plan : Schedule 20920668312 20924005008 69676211529 69687855478 :=
  .leaf slice bounds.1

end Direct300.S5985
