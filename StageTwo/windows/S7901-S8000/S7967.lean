import Direct300.Schedule

namespace Direct300.S7967

def slice : Slice := ⟨27491239688, 27494535335, 92754519249, 92766163200, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205978 := by decide +kernel

def plan : Schedule 27491239688 27494535335 92754519249 92766163200 :=
  .leaf slice bounds.1

end Direct300.S7967
