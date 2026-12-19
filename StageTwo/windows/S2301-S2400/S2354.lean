import Direct300.Schedule

namespace Direct300.S2354

def slice : Slice := ⟨8590858411, 8594336579, 27394893169, 27406538178, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217386 := by decide +kernel

def plan : Schedule 8590858411 8594336579 27394893169 27406538178 :=
  .leaf slice bounds.1

end Direct300.S2354
