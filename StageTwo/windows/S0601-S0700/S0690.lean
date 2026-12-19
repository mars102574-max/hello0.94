import Direct300.Schedule

namespace Direct300.S0690

def slice : Slice := ⟨2672074036, 2675752433, 8024169545, 8035801515, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 229900 := by decide +kernel

def plan : Schedule 2672074036 2675752433 8024169545 8035801515 :=
  .leaf slice bounds.1

end Direct300.S0690
