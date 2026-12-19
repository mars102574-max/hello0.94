import Direct300.Schedule

namespace Direct300.S4465

def slice : Slice := ⟨15817850410, 15821230201, 51977408430, 51989052382, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 211237 := by decide +kernel

def plan : Schedule 15817850410 15821230201 51977408430 51989052382 :=
  .leaf slice bounds.1

end Direct300.S4465
