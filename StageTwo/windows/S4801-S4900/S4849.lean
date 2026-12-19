import Direct300.Schedule

namespace Direct300.S4849

def slice : Slice := ⟨17113310031, 17116677577, 56448685003, 56460328952, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210472 := by decide +kernel

def plan : Schedule 17113310031 17116677577 56448685003 56460328952 :=
  .leaf slice bounds.1

end Direct300.S4849
