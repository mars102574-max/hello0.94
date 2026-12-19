import Direct300.Schedule

namespace Direct300.S8887

def slice : Slice := ⟨30516007246, 30519287469, 103466952705, 103478596654, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205014 := by decide +kernel

def plan : Schedule 30516007246 30519287469 103466952705 103478596654 :=
  .leaf slice bounds.1

end Direct300.S8887
