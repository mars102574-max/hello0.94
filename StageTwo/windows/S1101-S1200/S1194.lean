import Direct300.Schedule

namespace Direct300.S1194

def slice : Slice := ⟨4500000000, 4503588438, 13886682231, 13898327243, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 224278 := by decide +kernel

def plan : Schedule 4500000000 4503588438 13886682231 13898327243 :=
  .leaf slice bounds.1

end Direct300.S1194
