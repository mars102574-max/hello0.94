import Direct300.Schedule

namespace Direct300.S5354

def slice : Slice := ⟨18810178115, 18813531071, 62328879453, 62340523401, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209560 := by decide +kernel

def plan : Schedule 18810178115 18813531071 62328879453 62340523401 :=
  .leaf slice bounds.1

end Direct300.S5354
