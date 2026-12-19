import Direct300.Schedule

namespace Direct300.S8613

def slice : Slice := ⟨29616623794, 29619908422, 100276510568, 100288154515, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205290 := by decide +kernel

def plan : Schedule 29616623794 29619908422 100276510568 100288154515 :=
  .leaf slice bounds.1

end Direct300.S8613
