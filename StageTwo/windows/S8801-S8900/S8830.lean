import Direct300.Schedule

namespace Direct300.S8830

def slice : Slice := ⟨30329008337, 30332289464, 102803247586, 102814891535, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205071 := by decide +kernel

def plan : Schedule 30329008337 30332289464 102803247586 102814891535 :=
  .leaf slice bounds.1

end Direct300.S8830
