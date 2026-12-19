import Direct300.Schedule

namespace Direct300.S9013

def slice : Slice := ⟨30929191498, 30932469744, 104934090330, 104945734277, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 204891 := by decide +kernel

def plan : Schedule 30929191498 30932469744 104934090330 104945734277 :=
  .leaf slice bounds.1

end Direct300.S9013
