import Direct300.Schedule

namespace Direct300.S6568

def slice : Slice := ⟨22861982893, 22865306141, 76464634032, 76476277981, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207703 := by decide +kernel

def plan : Schedule 22861982893 22865306141 76464634032 76476277981 :=
  .leaf slice bounds.1

end Direct300.S6568
