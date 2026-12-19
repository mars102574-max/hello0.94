import Direct300.Schedule

namespace Direct300.S1708

def slice : Slice := ⟨6328338730, 6331868169, 19872217078, 19883862089, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 220590 := by decide +kernel

def plan : Schedule 6328338730 6331868169 19872217078 19883862089 :=
  .leaf slice bounds.1

end Direct300.S1708
