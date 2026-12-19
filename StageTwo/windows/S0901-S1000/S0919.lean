import Direct300.Schedule

namespace Direct300.S0919

def slice : Slice := ⟨3508464321, 3512093015, 10687890587, 10699522558, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 226794 := by decide +kernel

def plan : Schedule 3508464321 3512093015 10687890587 10699522558 :=
  .leaf slice bounds.1

end Direct300.S0919
