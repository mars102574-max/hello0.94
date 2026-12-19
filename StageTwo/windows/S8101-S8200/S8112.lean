import Direct300.Schedule

namespace Direct300.S8112

def slice : Slice := ⟨27968923804, 27972216895, 94442891912, 94454535862, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205819 := by decide +kernel

def plan : Schedule 27968923804 27972216895 94442891912 94454535862 :=
  .leaf slice bounds.1

end Direct300.S8112
