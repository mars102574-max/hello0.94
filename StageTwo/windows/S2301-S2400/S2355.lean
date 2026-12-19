import Direct300.Schedule

namespace Direct300.S2355

def slice : Slice := ⟨8594336579, 8597814680, 27406538178, 27418183187, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217382 := by decide +kernel

def plan : Schedule 8594336579 8597814680 27406538178 27418183187 :=
  .leaf slice bounds.1

end Direct300.S2355
