import Direct300.Schedule

namespace Direct300.S8351

def slice : Slice := ⟨28755481395, 28758770380, 97225795822, 97237439770, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205562 := by decide +kernel

def plan : Schedule 28755481395 28758770380 97225795822 97237439770 :=
  .leaf slice bounds.1

end Direct300.S8351
