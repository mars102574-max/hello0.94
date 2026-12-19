import Direct300.Schedule

namespace Direct300.S0610

def slice : Slice := ⟨2376939734, 2380639911, 7093611975, 7105243946, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 231262 := by decide +kernel

def plan : Schedule 2376939734 2380639911 7093611975 7105243946 :=
  .leaf slice bounds.1

end Direct300.S0610
