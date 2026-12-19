import Direct300.Schedule

namespace Direct300.S8179

def slice : Slice := ⟨28189522425, 28192814352, 95223036523, 95234680473, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205746 := by decide +kernel

def plan : Schedule 28189522425 28192814352 95223036523 95234680473 :=
  .leaf slice bounds.1

end Direct300.S8179
