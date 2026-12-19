import Direct300.Schedule

namespace Direct300.S1270

def slice : Slice := ⟨4772330334, 4775908464, 14771702950, 14783347957, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 223634 := by decide +kernel

def plan : Schedule 4772330334 4775908464 14771702950 14783347957 :=
  .leaf slice bounds.1

end Direct300.S1270
