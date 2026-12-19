import Direct300.Schedule

namespace Direct300.S2402

def slice : Slice := ⟨8757735532, 8761210523, 27953853622, 27965498633, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 217187 := by decide +kernel

def plan : Schedule 8757735532 8761210523 27953853622 27965498633 :=
  .leaf slice bounds.1

end Direct300.S2402
