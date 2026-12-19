import Direct300.Schedule

namespace Direct300.S8251

def slice : Slice := ⟨28426497091, 28429787778, 96061400883, 96073044830, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205668 := by decide +kernel

def plan : Schedule 28426497091 28429787778 96061400883 96073044830 :=
  .leaf slice bounds.1

end Direct300.S8251
