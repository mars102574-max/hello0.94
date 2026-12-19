import Direct300.Schedule

namespace Direct300.S1977

def slice : Slice := ⟨7274516797, 7278022677, 23004724616, 23016369623, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 219118 := by decide +kernel

def plan : Schedule 7274516797 7278022677 23004724616 23016369623 :=
  .leaf slice bounds.1

end Direct300.S1977
