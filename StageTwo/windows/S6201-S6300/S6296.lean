import Direct300.Schedule

namespace Direct300.S6296

def slice : Slice := ⟨21957232344, 21960561698, 73297479791, 73309123741, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208085 := by decide +kernel

def plan : Schedule 21957232344 21960561698 73297479791 73309123741 :=
  .leaf slice bounds.1

end Direct300.S6296
