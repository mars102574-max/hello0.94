import Direct300.Schedule

namespace Direct300.S2520

def slice : Slice := ⟨9167340299, 9170807763, 29327964735, 29339609743, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 216717 := by decide +kernel

def plan : Schedule 9167340299 9170807763 29327964735 29339609743 :=
  .leaf slice bounds.1

end Direct300.S2520
