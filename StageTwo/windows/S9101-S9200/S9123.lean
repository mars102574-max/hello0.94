import Direct300.Schedule

namespace Direct300.S9123

def slice : Slice := ⟨31289705678, 31292982223, 106214924765, 106226568714, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204785 := by decide +kernel

def plan : Schedule 31289705678 31292982223 106214924765 106226568714 :=
  .leaf slice bounds.1

end Direct300.S9123
