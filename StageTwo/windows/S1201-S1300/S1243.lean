import Direct300.Schedule

namespace Direct300.S1243

def slice : Slice := ⟨4675670843, 4679252557, 14457287693, 14468932706, 11645013⟩

theorem bounds : slice.Valid ∧ slice.pages = 223858 := by decide +kernel

def plan : Schedule 4675670843 4679252557 14457287693 14468932706 :=
  .leaf slice bounds.1

end Direct300.S1243
