import Direct300.Schedule

namespace Direct300.S7970

def slice : Slice := ⟨27501126574, 27504422166, 92789451100, 92801095046, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 205975 := by decide +kernel

def plan : Schedule 27501126574 27504422166 92789451100 92801095046 :=
  .leaf slice bounds.1

end Direct300.S7970
