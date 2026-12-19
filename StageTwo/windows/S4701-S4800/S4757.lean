import Direct300.Schedule

namespace Direct300.S4757

def slice : Slice := ⟨16803364425, 16806734806, 55377441658, 55389085606, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210649 := by decide +kernel

def plan : Schedule 16803364425 16806734806 55377441658 55389085606 :=
  .leaf slice bounds.1

end Direct300.S4757
