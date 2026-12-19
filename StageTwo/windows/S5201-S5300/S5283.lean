import Direct300.Schedule

namespace Direct300.S5283

def slice : Slice := ⟨18572047868, 18575402783, 61502159045, 61513802995, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209683 := by decide +kernel

def plan : Schedule 18572047868 18575402783 61502159045 61513802995 :=
  .leaf slice bounds.1

end Direct300.S5283
