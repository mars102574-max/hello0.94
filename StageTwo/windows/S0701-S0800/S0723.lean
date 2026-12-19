import Direct300.Schedule

namespace Direct300.S0723

def slice : Slice := ⟨2793328920, 2796999125, 8408024543, 8419656513, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 229388 := by decide +kernel

def plan : Schedule 2793328920 2796999125 8408024543 8419656513 :=
  .leaf slice bounds.1

end Direct300.S0723
