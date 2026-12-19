import Direct300.Schedule

namespace Direct300.S8130

def slice : Slice := ⟨28028196773, 28031489550, 94652483003, 94664126951, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205799 := by decide +kernel

def plan : Schedule 28028196773 28031489550 94652483003 94664126951 :=
  .leaf slice bounds.1

end Direct300.S8130
