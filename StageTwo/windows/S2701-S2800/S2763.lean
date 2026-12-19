import Direct300.Schedule

namespace Direct300.S2763

def slice : Slice := ⟨10008167789, 10011620896, 32157702025, 32169347035, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215820 := by decide +kernel

def plan : Schedule 10008167789 10011620896 32157702025 32169347035 :=
  .leaf slice bounds.1

end Direct300.S2763
