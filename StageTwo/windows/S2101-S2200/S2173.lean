import Direct300.Schedule

namespace Direct300.S2173

def slice : Slice := ⟨7960175462, 7963666280, 25287146462, 25298791472, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 218177 := by decide +kernel

def plan : Schedule 7960175462 7963666280 25287146462 25298791472 :=
  .leaf slice bounds.1

end Direct300.S2173
