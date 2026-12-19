import Direct300.Schedule

namespace Direct300.S4263

def slice : Slice := ⟨15134403981, 15137790989, 49625216169, 49636861177, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 211688 := by decide +kernel

def plan : Schedule 15134403981 15137790989 49625216169 49636861177 :=
  .leaf slice bounds.1

end Direct300.S4263
