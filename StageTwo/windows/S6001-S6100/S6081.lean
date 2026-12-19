import Direct300.Schedule

namespace Direct300.S6081

def slice : Slice := ⟨21240881126, 21244215512, 70794030671, 70805674620, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208400 := by decide +kernel

def plan : Schedule 21240881126 21244215512 70794030671 70805674620 :=
  .leaf slice bounds.1

end Direct300.S6081
