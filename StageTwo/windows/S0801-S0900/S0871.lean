import Direct300.Schedule

namespace Direct300.S0871

def slice : Slice := ⟨3334063689, 3337701587, 10129556046, 10141188016, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 227369 := by decide +kernel

def plan : Schedule 3334063689 3337701587 10129556046 10141188016 :=
  .leaf slice bounds.1

end Direct300.S0871
