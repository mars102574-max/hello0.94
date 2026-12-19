import Direct300.Schedule

namespace Direct300.S4744

def slice : Slice := ⟨16759546634, 16762917421, 55226070314, 55237714265, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210675 := by decide +kernel

def plan : Schedule 16759546634 16762917421 55226070314 55237714265 :=
  .leaf slice bounds.1

end Direct300.S4744
