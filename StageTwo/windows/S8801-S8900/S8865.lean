import Direct300.Schedule

namespace Direct300.S8865

def slice : Slice := ⟨30443838334, 30447118906, 103210785814, 103222429767, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 205036 := by decide +kernel

def plan : Schedule 30443838334 30447118906 103210785814 103222429767 :=
  .leaf slice bounds.1

end Direct300.S8865
