import Direct300.Schedule

namespace Direct300.S4250

def slice : Slice := ⟨15090369675, 15093757140, 49473831047, 49485476055, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 211717 := by decide +kernel

def plan : Schedule 15090369675 15093757140 49473831047 49485476055 :=
  .leaf slice bounds.1

end Direct300.S4250
