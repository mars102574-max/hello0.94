import Direct300.Schedule

namespace Direct300.S9085

def slice : Slice := ⟨31165185561, 31168462691, 105772454687, 105784098636, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204821 := by decide +kernel

def plan : Schedule 31165185561 31168462691 105772454687 105784098636 :=
  .leaf slice bounds.1

end Direct300.S9085
