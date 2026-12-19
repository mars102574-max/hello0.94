import Direct300.Schedule

namespace Direct300.S6194

def slice : Slice := ⟨21617516857, 21620848574, 72109796955, 72121440901, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 208233 := by decide +kernel

def plan : Schedule 21617516857 21620848574 72109796955 72121440901 :=
  .leaf slice bounds.1

end Direct300.S6194
