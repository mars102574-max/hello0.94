import Direct300.Schedule

namespace Direct300.S4823

def slice : Slice := ⟨17025743112, 17029111453, 56145942320, 56157586269, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210522 := by decide +kernel

def plan : Schedule 17025743112 17029111453 56145942320 56157586269 :=
  .leaf slice bounds.1

end Direct300.S4823
