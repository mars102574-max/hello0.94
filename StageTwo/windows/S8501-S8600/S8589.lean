import Direct300.Schedule

namespace Direct300.S8589

def slice : Slice := ⟨29537787799, 29541072821, 99997055779, 100008699730, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205314 := by decide +kernel

def plan : Schedule 29537787799 29541072821 99997055779 100008699730 :=
  .leaf slice bounds.1

end Direct300.S8589
