import Direct300.Schedule

namespace Direct300.S1361

def slice : Slice := ⟨5097416587, 5100983227, 15831398808, 15843043815, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 222915 := by decide +kernel

def plan : Schedule 5097416587 5100983227 15831398808 15843043815 :=
  .leaf slice bounds.1

end Direct300.S1361
