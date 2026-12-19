import Direct300.Schedule

namespace Direct300.S7094

def slice : Slice := ⟨24607065879, 24610378061, 82589351418, 82600995369, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207012 := by decide +kernel

def plan : Schedule 24607065879 24610378061 82589351418 82600995369 :=
  .leaf slice bounds.1

end Direct300.S7094
