import Direct300.Schedule

namespace Direct300.S8176

def slice : Slice := ⟨28179646541, 28182938520, 95188104676, 95199748626, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205749 := by decide +kernel

def plan : Schedule 28179646541 28182938520 95188104676 95199748626 :=
  .leaf slice bounds.1

end Direct300.S8176
