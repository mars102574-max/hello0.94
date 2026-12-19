import Direct300.Schedule

namespace Direct300.S6938

def slice : Slice := ⟨24090116383, 24093431751, 80772895312, 80784539261, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207211 := by decide +kernel

def plan : Schedule 24090116383 24093431751 80772895312 80784539261 :=
  .leaf slice bounds.1

end Direct300.S6938
