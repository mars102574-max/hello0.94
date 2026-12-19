import Direct300.Schedule

namespace Direct300.S2635

def slice : Slice := ⟨9565697948, 9569158439, 30667140818, 30678785830, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 216281 := by decide +kernel

def plan : Schedule 9565697948 9569158439 30667140818 30678785830 :=
  .leaf slice bounds.1

end Direct300.S2635
