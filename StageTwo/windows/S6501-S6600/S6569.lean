import Direct300.Schedule

namespace Direct300.S6569

def slice : Slice := ⟨22865306141, 22868629367, 76476277981, 76487921931, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207702 := by decide +kernel

def plan : Schedule 22865306141 22868629367 76476277981 76487921931 :=
  .leaf slice bounds.1

end Direct300.S6569
