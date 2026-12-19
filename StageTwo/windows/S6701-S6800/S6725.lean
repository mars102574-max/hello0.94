import Direct300.Schedule

namespace Direct300.S6725

def slice : Slice := ⟨23383466401, 23386786248, 78292734088, 78304378038, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207491 := by decide +kernel

def plan : Schedule 23383466401 23386786248 78292734088 78304378038 :=
  .leaf slice bounds.1

end Direct300.S6725
