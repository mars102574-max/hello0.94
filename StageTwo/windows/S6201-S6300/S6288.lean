import Direct300.Schedule

namespace Direct300.S6288

def slice : Slice := ⟨21930596686, 21933926223, 73204328199, 73215972145, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 208097 := by decide +kernel

def plan : Schedule 21930596686 21933926223 73204328199 73215972145 :=
  .leaf slice bounds.1

end Direct300.S6288
