import Direct300.Schedule

namespace Direct300.S1978

def slice : Slice := ⟨7278022677, 7281528477, 23016369623, 23028014634, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 219113 := by decide +kernel

def plan : Schedule 7278022677 7281528477 23016369623 23028014634 :=
  .leaf slice bounds.1

end Direct300.S1978
