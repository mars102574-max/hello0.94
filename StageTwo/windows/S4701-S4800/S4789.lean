import Direct300.Schedule

namespace Direct300.S4789

def slice : Slice := ⟨16911201211, 16914570599, 55750048038, 55761691987, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210587 := by decide +kernel

def plan : Schedule 16911201211 16914570599 55750048038 55761691987 :=
  .leaf slice bounds.1

end Direct300.S4789
