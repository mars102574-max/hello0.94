import Direct300.Schedule

namespace Direct300.S2399

def slice : Slice := ⟨8747310167, 8750785354, 27918918594, 27930563603, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217200 := by decide +kernel

def plan : Schedule 8747310167 8750785354 27918918594 27930563603 :=
  .leaf slice bounds.1

end Direct300.S2399
