import Direct300.Schedule

namespace Direct300.S0788

def slice : Slice := ⟨3031404503, 3035059705, 9164102568, 9175734539, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 228451 := by decide +kernel

def plan : Schedule 3031404503 3035059705 9164102568 9175734539 :=
  .leaf slice bounds.1

end Direct300.S0788
