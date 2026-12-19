import Direct300.Schedule

namespace Direct300.S1893

def slice : Slice := ⟨6979729286, 6983242128, 22026543823, 22038188834, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 219553 := by decide +kernel

def plan : Schedule 6979729286 6983242128 22026543823 22038188834 :=
  .leaf slice bounds.1

end Direct300.S1893
