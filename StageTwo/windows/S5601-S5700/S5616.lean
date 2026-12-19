import Direct300.Schedule

namespace Direct300.S5616

def slice : Slice := ⟨19687732370, 19691078335, 65379594196, 65391238146, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209123 := by decide +kernel

def plan : Schedule 19687732370 19691078335 65379594196 65391238146 :=
  .leaf slice bounds.1

end Direct300.S5616
