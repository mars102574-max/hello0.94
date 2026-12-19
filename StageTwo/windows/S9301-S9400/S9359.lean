import Direct300.Schedule

namespace Direct300.S9359

def slice : Slice := ⟨32062548159, 32065821128, 108962896822, 108974540772, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204561 := by decide +kernel

def plan : Schedule 32062548159 32065821128 108962896822 108974540772 :=
  .leaf slice bounds.1

end Direct300.S9359
