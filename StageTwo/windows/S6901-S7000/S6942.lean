import Direct300.Schedule

namespace Direct300.S6942

def slice : Slice := ⟨24103377732, 24106693018, 80819471110, 80831115061, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207206 := by decide +kernel

def plan : Schedule 24103377732 24106693018 80819471110 80831115061 :=
  .leaf slice bounds.1

end Direct300.S6942
