import Direct300.Schedule

namespace Direct300.S7966

def slice : Slice := ⟨27487944024, 27491239688, 92742875299, 92754519249, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205979 := by decide +kernel

def plan : Schedule 27487944024 27491239688 92742875299 92754519249 :=
  .leaf slice bounds.1

end Direct300.S7966
