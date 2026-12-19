import Direct300.Schedule

namespace Direct300.S2044

def slice : Slice := ⟨7509233984, 7512734540, 23784940245, 23796585256, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 218785 := by decide +kernel

def plan : Schedule 7509233984 7512734540 23784940245 23796585256 :=
  .leaf slice bounds.1

end Direct300.S2044
