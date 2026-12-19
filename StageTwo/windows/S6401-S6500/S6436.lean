import Direct300.Schedule

namespace Direct300.S6436

def slice : Slice := ⟨22423120154, 22426446330, 74927632708, 74939276657, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207886 := by decide +kernel

def plan : Schedule 22423120154 22426446330 74927632708 74939276657 :=
  .leaf slice bounds.1

end Direct300.S6436
