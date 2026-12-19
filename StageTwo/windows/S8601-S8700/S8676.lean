import Direct300.Schedule

namespace Direct300.S8676

def slice : Slice := ⟨29823523531, 29826807133, 101010079378, 101021723327, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205226 := by decide +kernel

def plan : Schedule 29823523531 29826807133 101010079378 101021723327 :=
  .leaf slice bounds.1

end Direct300.S8676
