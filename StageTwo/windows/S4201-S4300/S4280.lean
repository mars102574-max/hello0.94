import Direct300.Schedule

namespace Direct300.S4280

def slice : Slice := ⟨15191978359, 15195364773, 49823181327, 49834826340, 11645013⟩

theorem bounds : slice.Valid ∧ slice.pages = 211651 := by decide +kernel

def plan : Schedule 15191978359 15195364773 49823181327 49834826340 :=
  .leaf slice bounds.1

end Direct300.S4280
