import Direct300.Schedule

namespace Direct300.S2221

def slice : Slice := ⟨8127653007, 8131140362, 25846106915, 25857751926, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 217960 := by decide +kernel

def plan : Schedule 8127653007 8131140362 25846106915 25857751926 :=
  .leaf slice bounds.1

end Direct300.S2221
