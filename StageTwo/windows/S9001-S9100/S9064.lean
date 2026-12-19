import Direct300.Schedule

namespace Direct300.S9064

def slice : Slice := ⟨31096362256, 31099639710, 105527931749, 105539575697, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204841 := by decide +kernel

def plan : Schedule 31096362256 31099639710 105527931749 105539575697 :=
  .leaf slice bounds.1

end Direct300.S9064
