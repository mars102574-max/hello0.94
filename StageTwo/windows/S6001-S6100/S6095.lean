import Direct300.Schedule

namespace Direct300.S6095

def slice : Slice := ⟨21287560368, 21290894421, 70957045961, 70968689910, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208379 := by decide +kernel

def plan : Schedule 21287560368 21290894421 70957045961 70968689910 :=
  .leaf slice bounds.1

end Direct300.S6095
