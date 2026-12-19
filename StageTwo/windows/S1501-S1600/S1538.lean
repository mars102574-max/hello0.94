import Direct300.Schedule

namespace Direct300.S1538

def slice : Slice := ⟨5726901572, 5730448090, 17892565475, 17904210486, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 221658 := by decide +kernel

def plan : Schedule 5726901572 5730448090 17892565475 17904210486 :=
  .leaf slice bounds.1

end Direct300.S1538
