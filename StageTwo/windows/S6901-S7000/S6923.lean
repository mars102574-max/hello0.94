import Direct300.Schedule

namespace Direct300.S6923

def slice : Slice := ⟨24040383375, 24043699054, 80598236070, 80609880020, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207230 := by decide +kernel

def plan : Schedule 24040383375 24043699054 80598236070 80609880020 :=
  .leaf slice bounds.1

end Direct300.S6923
