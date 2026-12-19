import Direct300.Schedule

namespace Direct300.S6682

def slice : Slice := ⟨23240692701, 23244013470, 77792044265, 77803688212, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207549 := by decide +kernel

def plan : Schedule 23240692701 23244013470 77792044265 77803688212 :=
  .leaf slice bounds.1

end Direct300.S6682
