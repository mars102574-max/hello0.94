import Direct300.Schedule

namespace Direct300.S0744

def slice : Slice := ⟨2870352923, 2874018125, 8652295905, 8663927875, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 229076 := by decide +kernel

def plan : Schedule 2870352923 2874018125 8652295905 8663927875 :=
  .leaf slice bounds.1

end Direct300.S0744
