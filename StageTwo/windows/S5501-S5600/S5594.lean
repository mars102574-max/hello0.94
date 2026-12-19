import Direct300.Schedule

namespace Direct300.S5594

def slice : Slice := ⟨19614114555, 19617461093, 65123427309, 65135071258, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209159 := by decide +kernel

def plan : Schedule 19614114555 19617461093 65123427309 65135071258 :=
  .leaf slice bounds.1

end Direct300.S5594
