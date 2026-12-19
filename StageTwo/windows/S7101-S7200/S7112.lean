import Direct300.Schedule

namespace Direct300.S7112

def slice : Slice := ⟨24666682065, 24669993884, 82798942509, 82810586458, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206989 := by decide +kernel

def plan : Schedule 24666682065 24669993884 82798942509 82810586458 :=
  .leaf slice bounds.1

end Direct300.S7112
