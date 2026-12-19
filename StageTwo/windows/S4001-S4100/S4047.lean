import Direct300.Schedule

namespace Direct300.S4047

def slice : Slice := ⟨14401972383, 14405367186, 47109894132, 47121539140, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 212176 := by decide +kernel

def plan : Schedule 14401972383 14405367186 47109894132 47121539140 :=
  .leaf slice bounds.1

end Direct300.S4047
