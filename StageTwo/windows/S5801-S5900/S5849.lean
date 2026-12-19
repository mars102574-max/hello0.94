import Direct300.Schedule

namespace Direct300.S5849

def slice : Slice := ⟨20466649626, 20469989665, 68092634407, 68104278359, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 208753 := by decide +kernel

def plan : Schedule 20466649626 20469989665 68092634407 68104278359 :=
  .leaf slice bounds.1

end Direct300.S5849
