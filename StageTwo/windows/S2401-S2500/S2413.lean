import Direct300.Schedule

namespace Direct300.S2413

def slice : Slice := ⟨8795956835, 8799431107, 28081948728, 28093593737, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217142 := by decide +kernel

def plan : Schedule 8795956835 8799431107 28081948728 28093593737 :=
  .leaf slice bounds.1

end Direct300.S2413
