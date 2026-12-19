import Direct300.Schedule

namespace Direct300.S1420

def slice : Slice := ⟨5307643501, 5311203132, 16518454363, 16530099374, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 222477 := by decide +kernel

def plan : Schedule 5307643501 5311203132 16518454363 16530099374 :=
  .leaf slice bounds.1

end Direct300.S1420
