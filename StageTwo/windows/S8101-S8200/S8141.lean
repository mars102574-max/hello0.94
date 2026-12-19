import Direct300.Schedule

namespace Direct300.S8141

def slice : Slice := ⟨28064416365, 28067708951, 94780566447, 94792210397, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205787 := by decide +kernel

def plan : Schedule 28064416365 28067708951 94780566447 94792210397 :=
  .leaf slice bounds.1

end Direct300.S8141
