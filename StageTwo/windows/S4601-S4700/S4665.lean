import Direct300.Schedule

namespace Direct300.S4665

def slice : Slice := ⟨16493155202, 16496528479, 54306198312, 54317842263, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210830 := by decide +kernel

def plan : Schedule 16493155202 16496528479 54306198312 54317842263 :=
  .leaf slice bounds.1

end Direct300.S4665
