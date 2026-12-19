import Direct300.Schedule

namespace Direct300.S6722

def slice : Slice := ⟨23373506731, 23376826643, 78257802238, 78269446190, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 207495 := by decide +kernel

def plan : Schedule 23373506731 23376826643 78257802238 78269446190 :=
  .leaf slice bounds.1

end Direct300.S6722
