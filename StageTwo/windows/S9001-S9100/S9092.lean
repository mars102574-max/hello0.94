import Direct300.Schedule

namespace Direct300.S9092

def slice : Slice := ⟨31188125149, 31191402171, 105853962333, 105865606281, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204814 := by decide +kernel

def plan : Schedule 31188125149 31191402171 105853962333 105865606281 :=
  .leaf slice bounds.1

end Direct300.S9092
