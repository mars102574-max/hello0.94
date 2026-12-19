import Direct300.Schedule

namespace Direct300.S4552

def slice : Slice := ⟨16111768266, 16115145184, 52990432030, 53002075977, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 211058 := by decide +kernel

def plan : Schedule 16111768266 16115145184 52990432030 53002075977 :=
  .leaf slice bounds.1

end Direct300.S4552
