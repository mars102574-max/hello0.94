import Direct300.Schedule

namespace Direct300.S6044

def slice : Slice := ⟨21117492017, 21120827289, 70363204542, 70374848491, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208455 := by decide +kernel

def plan : Schedule 21117492017 21120827289 70363204542 70374848491 :=
  .leaf slice bounds.1

end Direct300.S6044
