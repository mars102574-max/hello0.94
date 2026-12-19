import Direct300.Schedule

namespace Direct300.S0053

def slice : Slice := ⟨233169529, 237383485, 609696374, 621391807, 11695433⟩

theorem bounds : slice.Valid ∧ slice.pages = 263373 := by decide +kernel

def plan : Schedule 233169529 237383485 609696374 621391807 :=
  .leaf slice bounds.1

end Direct300.S0053
