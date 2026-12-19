import Direct300.Schedule

namespace Direct300.S5377

def slice : Slice := ⟨18887289192, 18890641520, 62596690288, 62608334238, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209521 := by decide +kernel

def plan : Schedule 18887289192 18890641520 62596690288 62608334238 :=
  .leaf slice bounds.1

end Direct300.S5377
