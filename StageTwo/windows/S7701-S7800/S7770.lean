import Direct300.Schedule

namespace Direct300.S7770

def slice : Slice := ⟨26841647162, 26844946362, 90460661216, 90472305168, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206200 := by decide +kernel

def plan : Schedule 26841647162 26844946362 90460661216 90472305168 :=
  .leaf slice bounds.1

end Direct300.S7770
