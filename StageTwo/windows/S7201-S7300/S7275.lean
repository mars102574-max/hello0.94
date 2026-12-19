import Direct300.Schedule

namespace Direct300.S7275

def slice : Slice := ⟨25206244983, 25209553562, 84696906260, 84708550212, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206787 := by decide +kernel

def plan : Schedule 25206244983 25209553562 84696906260 84708550212 :=
  .leaf slice bounds.1

end Direct300.S7275
