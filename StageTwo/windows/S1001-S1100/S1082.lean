import Direct300.Schedule

namespace Direct300.S1082

def slice : Slice := ⟨4097627390, 4101228345, 12583901635, 12595533606, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 225060 := by decide +kernel

def plan : Schedule 4097627390 4101228345 12583901635 12595533606 :=
  .leaf slice bounds.1

end Direct300.S1082
