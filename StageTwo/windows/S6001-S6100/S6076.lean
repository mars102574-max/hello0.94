import Direct300.Schedule

namespace Direct300.S6076

def slice : Slice := ⟨21224208835, 21227543341, 70735810923, 70747454872, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208407 := by decide +kernel

def plan : Schedule 21224208835 21227543341 70735810923 70747454872 :=
  .leaf slice bounds.1

end Direct300.S6076
