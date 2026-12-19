import Direct300.Schedule

namespace Direct300.S0676

def slice : Slice := ⟨2620549528, 2624231531, 7861321971, 7872953940, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 230126 := by decide +kernel

def plan : Schedule 2620549528 2624231531 7861321971 7872953940 :=
  .leaf slice bounds.1

end Direct300.S0676
