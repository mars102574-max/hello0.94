import Direct300.Schedule

namespace Direct300.S6287

def slice : Slice := ⟨21927267125, 21930596686, 73192684250, 73204328199, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208098 := by decide +kernel

def plan : Schedule 21927267125 21930596686 73192684250 73204328199 :=
  .leaf slice bounds.1

end Direct300.S6287
