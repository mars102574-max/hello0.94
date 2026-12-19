import Direct300.Schedule

namespace Direct300.S2074

def slice : Slice := ⟨7614216869, 7617715102, 24134290528, 24145935540, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 218640 := by decide +kernel

def plan : Schedule 7614216869 7617715102 24134290528 24145935540 :=
  .leaf slice bounds.1

end Direct300.S2074
