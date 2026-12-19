import Direct300.Schedule

namespace Direct300.S8113

def slice : Slice := ⟨27972216895, 27975509969, 94454535862, 94466179814, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205818 := by decide +kernel

def plan : Schedule 27972216895 27975509969 94454535862 94466179814 :=
  .leaf slice bounds.1

end Direct300.S8113
