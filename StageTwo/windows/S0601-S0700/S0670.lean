import Direct300.Schedule

namespace Direct300.S0670

def slice : Slice := ⟨2598452023, 2602135596, 7791530151, 7803162121, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 230224 := by decide +kernel

def plan : Schedule 2598452023 2602135596 7791530151 7803162121 :=
  .leaf slice bounds.1

end Direct300.S0670
