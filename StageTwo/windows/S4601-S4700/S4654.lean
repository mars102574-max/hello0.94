import Direct300.Schedule

namespace Direct300.S4654

def slice : Slice := ⟨16456047060, 16459420687, 54178114868, 54189758818, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210852 := by decide +kernel

def plan : Schedule 16456047060 16459420687 54178114868 54189758818 :=
  .leaf slice bounds.1

end Direct300.S4654
