import Direct300.Schedule

namespace Direct300.S9246

def slice : Slice := ⟨31692605994, 31695880663, 107647130541, 107658774491, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204667 := by decide +kernel

def plan : Schedule 31692605994 31695880663 107647130541 107658774491 :=
  .leaf slice bounds.1

end Direct300.S9246
