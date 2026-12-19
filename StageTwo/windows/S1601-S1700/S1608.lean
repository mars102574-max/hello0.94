import Direct300.Schedule

namespace Direct300.S1608

def slice : Slice := ⟨5974904913, 5978444160, 18707716137, 18719361146, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 221203 := by decide +kernel

def plan : Schedule 5974904913 5978444160 18707716137 18719361146 :=
  .leaf slice bounds.1

end Direct300.S1608
