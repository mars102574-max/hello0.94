import Direct300.Schedule

namespace Direct300.S4825

def slice : Slice := ⟨17032479763, 17035848043, 56169230216, 56180874166, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210518 := by decide +kernel

def plan : Schedule 17032479763 17035848043 56169230216 56180874166 :=
  .leaf slice bounds.1

end Direct300.S4825
