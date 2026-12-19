import Direct300.Schedule

namespace Direct300.S0900

def slice : Slice := ⟨3439483483, 3443115756, 10466883164, 10478515135, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 227018 := by decide +kernel

def plan : Schedule 3439483483 3443115756 10466883164 10478515135 :=
  .leaf slice bounds.1

end Direct300.S0900
