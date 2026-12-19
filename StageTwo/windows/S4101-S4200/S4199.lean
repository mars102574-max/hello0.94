import Direct300.Schedule

namespace Direct300.S4199

def slice : Slice := ⟨14917562063, 14920951335, 48879935567, 48891580575, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 211830 := by decide +kernel

def plan : Schedule 14917562063 14920951335 48879935567 48891580575 :=
  .leaf slice bounds.1

end Direct300.S4199
