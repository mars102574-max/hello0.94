import Direct300.Schedule

namespace Direct300.S2641

def slice : Slice := ⟨9586460003, 9589920138, 30737010877, 30748655884, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 216259 := by decide +kernel

def plan : Schedule 9586460003 9589920138 30737010877 30748655884 :=
  .leaf slice bounds.1

end Direct300.S2641
