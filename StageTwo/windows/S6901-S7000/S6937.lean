import Direct300.Schedule

namespace Direct300.S6937

def slice : Slice := ⟨24086800994, 24090116383, 80761251363, 80772895312, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207212 := by decide +kernel

def plan : Schedule 24086800994 24090116383 80761251363 80772895312 :=
  .leaf slice bounds.1

end Direct300.S6937
