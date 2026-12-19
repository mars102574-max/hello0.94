import Direct300.Schedule

namespace Direct300.S2536

def slice : Slice := ⟨9222812293, 9226278767, 29514284887, 29525929896, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216655 := by decide +kernel

def plan : Schedule 9222812293 9226278767 29514284887 29525929896 :=
  .leaf slice bounds.1

end Direct300.S2536
