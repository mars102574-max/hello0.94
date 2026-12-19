import Direct300.Schedule

namespace Direct300.S1788

def slice : Slice := ⟨6610398807, 6613920839, 20803817834, 20815462843, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 220127 := by decide +kernel

def plan : Schedule 6610398807 6613920839 20803817834 20815462843 :=
  .leaf slice bounds.1

end Direct300.S1788
