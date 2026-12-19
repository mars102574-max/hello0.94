import Direct300.Schedule

namespace Direct300.S2649

def slice : Slice := ⟨9614139435, 9617599099, 30830170950, 30841815961, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 216229 := by decide +kernel

def plan : Schedule 9614139435 9617599099 30830170950 30841815961 :=
  .leaf slice bounds.1

end Direct300.S2649
