import Direct300.Schedule

namespace Direct300.S4451

def slice : Slice := ⟨15770529835, 15773910094, 51814393138, 51826037089, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 211267 := by decide +kernel

def plan : Schedule 15770529835 15773910094 51814393138 51826037089 :=
  .leaf slice bounds.1

end Direct300.S4451
