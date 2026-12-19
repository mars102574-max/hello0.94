import Direct300.Schedule

namespace Direct300.S1764

def slice : Slice := ⟨6525842804, 6529367020, 20524337606, 20535982617, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 220264 := by decide +kernel

def plan : Schedule 6525842804 6529367020 20524337606 20535982617 :=
  .leaf slice bounds.1

end Direct300.S1764
