import Direct300.Schedule

namespace Direct300.S1863

def slice : Slice := ⟨6874304342, 6877819751, 21677193541, 21688838548, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 219714 := by decide +kernel

def plan : Schedule 6874304342 6877819751 21677193541 21688838548 :=
  .leaf slice bounds.1

end Direct300.S1863
