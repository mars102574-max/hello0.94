import Direct300.Schedule

namespace Direct300.S6570

def slice : Slice := ⟨22868629367, 22871952571, 76487921931, 76499565880, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207701 := by decide +kernel

def plan : Schedule 22868629367 22871952571 76487921931 76499565880 :=
  .leaf slice bounds.1

end Direct300.S6570
