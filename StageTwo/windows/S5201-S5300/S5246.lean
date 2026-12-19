import Direct300.Schedule

namespace Direct300.S5246

def slice : Slice := ⟨18447896424, 18451252371, 61071332916, 61082976865, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209747 := by decide +kernel

def plan : Schedule 18447896424 18451252371 61071332916 61082976865 :=
  .leaf slice bounds.1

end Direct300.S5246
