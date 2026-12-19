import Direct300.Schedule

namespace Direct300.S2172

def slice : Slice := ⟨7956684571, 7960175462, 25275501453, 25287146462, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 218181 := by decide +kernel

def plan : Schedule 7956684571 7960175462 25275501453 25287146462 :=
  .leaf slice bounds.1

end Direct300.S2172
