import Direct300.Schedule

namespace Direct300.S1867

def slice : Slice := ⟨6888365463, 6891880528, 21723773578, 21735418589, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 219692 := by decide +kernel

def plan : Schedule 6888365463 6891880528 21723773578 21735418589 :=
  .leaf slice bounds.1

end Direct300.S1867
