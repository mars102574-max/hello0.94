import Direct300.Schedule

namespace Direct300.S0669

def slice : Slice := ⟨2594768187, 2598452023, 7779898182, 7791530151, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 230240 := by decide +kernel

def plan : Schedule 2594768187 2598452023 7779898182 7791530151 :=
  .leaf slice bounds.1

end Direct300.S0669
