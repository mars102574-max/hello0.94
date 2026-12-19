import Direct300.Schedule

namespace Direct300.S8571

def slice : Slice := ⟨29478654604, 29481939922, 99787464689, 99799108642, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 205333 := by decide +kernel

def plan : Schedule 29478654604 29481939922 99787464689 99799108642 :=
  .leaf slice bounds.1

end Direct300.S8571
