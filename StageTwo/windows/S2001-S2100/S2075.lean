import Direct300.Schedule

namespace Direct300.S2075

def slice : Slice := ⟨7617715102, 7621213257, 24145935540, 24157580548, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 218635 := by decide +kernel

def plan : Schedule 7617715102 7621213257 24145935540 24157580548 :=
  .leaf slice bounds.1

end Direct300.S2075
