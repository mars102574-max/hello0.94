import Direct300.Schedule

namespace Direct300.S6821

def slice : Slice := ⟨23702074690, 23705392499, 79410553232, 79422197179, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207364 := by decide +kernel

def plan : Schedule 23702074690 23705392499 79410553232 79422197179 :=
  .leaf slice bounds.1

end Direct300.S6821
