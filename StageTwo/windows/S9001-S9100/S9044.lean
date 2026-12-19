import Direct300.Schedule

namespace Direct300.S9044

def slice : Slice := ⟨31030809906, 31034087671, 105295052759, 105306696709, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204861 := by decide +kernel

def plan : Schedule 31030809906 31034087671 105295052759 105306696709 :=
  .leaf slice bounds.1

end Direct300.S9044
