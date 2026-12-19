import Direct300.Schedule

namespace Direct300.S8175

def slice : Slice := ⟨28176354545, 28179646541, 95176460727, 95188104676, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205750 := by decide +kernel

def plan : Schedule 28176354545 28179646541 95176460727 95188104676 :=
  .leaf slice bounds.1

end Direct300.S8175
