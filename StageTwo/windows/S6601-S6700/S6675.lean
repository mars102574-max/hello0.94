import Direct300.Schedule

namespace Direct300.S6675

def slice : Slice := ⟨23217446709, 23220767629, 77710536619, 77722180566, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207558 := by decide +kernel

def plan : Schedule 23217446709 23220767629 77710536619 77722180566 :=
  .leaf slice bounds.1

end Direct300.S6675
