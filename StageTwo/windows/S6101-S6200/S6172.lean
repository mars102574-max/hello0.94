import Direct300.Schedule

namespace Direct300.S6172

def slice : Slice := ⟨21544213140, 21547545373, 71853630066, 71865274014, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208265 := by decide +kernel

def plan : Schedule 21544213140 21547545373 71853630066 71865274014 :=
  .leaf slice bounds.1

end Direct300.S6172
