import Direct300.Schedule

namespace Direct300.S7095

def slice : Slice := ⟨24610378061, 24613690222, 82600995369, 82612639317, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207011 := by decide +kernel

def plan : Schedule 24610378061 24613690222 82600995369 82612639317 :=
  .leaf slice bounds.1

end Direct300.S7095
