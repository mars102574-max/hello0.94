import Direct300.Schedule

namespace Direct300.S6380

def slice : Slice := ⟨22236818378, 22240145817, 74275571540, 74287215495, 11643955⟩

theorem bounds : slice.Valid ∧ slice.pages = 207965 := by decide +kernel

def plan : Schedule 22236818378 22240145817 74275571540 74287215495 :=
  .leaf slice bounds.1

end Direct300.S6380
