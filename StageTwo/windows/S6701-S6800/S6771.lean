import Direct300.Schedule

namespace Direct300.S6771

def slice : Slice := ⟨23536157282, 23539476149, 78828355759, 78839999709, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207430 := by decide +kernel

def plan : Schedule 23536157282 23539476149 78828355759 78839999709 :=
  .leaf slice bounds.1

end Direct300.S6771
