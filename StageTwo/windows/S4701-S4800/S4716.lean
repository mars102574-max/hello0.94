import Direct300.Schedule

namespace Direct300.S4716

def slice : Slice := ⟨16665151904, 16668523568, 54900039730, 54911683680, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210729 := by decide +kernel

def plan : Schedule 16665151904 16668523568 54900039730 54911683680 :=
  .leaf slice bounds.1

end Direct300.S4716
