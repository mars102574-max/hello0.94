import Direct300.Schedule

namespace Direct300.S2639

def slice : Slice := ⟨9579539554, 9582999808, 30713720856, 30725365867, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 216266 := by decide +kernel

def plan : Schedule 9579539554 9582999808 30713720856 30725365867 :=
  .leaf slice bounds.1

end Direct300.S2639
