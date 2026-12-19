import Direct300.Schedule

namespace Direct300.S5637

def slice : Slice := ⟨19757992178, 19761337598, 65624117134, 65635761085, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209089 := by decide +kernel

def plan : Schedule 19757992178 19761337598 65624117134 65635761085 :=
  .leaf slice bounds.1

end Direct300.S5637
