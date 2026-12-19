import Direct300.Schedule

namespace Direct300.S4788

def slice : Slice := ⟨16907831792, 16911201211, 55738404090, 55750048038, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210589 := by decide +kernel

def plan : Schedule 16907831792 16911201211 55738404090 55750048038 :=
  .leaf slice bounds.1

end Direct300.S4788
