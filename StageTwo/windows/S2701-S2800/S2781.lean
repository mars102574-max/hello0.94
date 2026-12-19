import Direct300.Schedule

namespace Direct300.S2781

def slice : Slice := ⟨10070315130, 10073767229, 32367312194, 32378957205, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 215757 := by decide +kernel

def plan : Schedule 10070315130 10073767229 32367312194 32378957205 :=
  .leaf slice bounds.1

end Direct300.S2781
