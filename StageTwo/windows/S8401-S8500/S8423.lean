import Direct300.Schedule

namespace Direct300.S8423

def slice : Slice := ⟨28992245248, 28995533021, 98064160181, 98075804129, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205486 := by decide +kernel

def plan : Schedule 28992245248 28995533021 98064160181 98075804129 :=
  .leaf slice bounds.1

end Direct300.S8423
