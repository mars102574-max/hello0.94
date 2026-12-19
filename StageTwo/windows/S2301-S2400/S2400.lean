import Direct300.Schedule

namespace Direct300.S2400

def slice : Slice := ⟨8750785354, 8754260476, 27930563603, 27942208613, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 217196 := by decide +kernel

def plan : Schedule 8750785354 8754260476 27930563603 27942208613 :=
  .leaf slice bounds.1

end Direct300.S2400
