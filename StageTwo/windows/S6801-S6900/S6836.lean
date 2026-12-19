import Direct300.Schedule

namespace Direct300.S6836

def slice : Slice := ⟨23751839625, 23755157119, 79585212472, 79596856422, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207344 := by decide +kernel

def plan : Schedule 23751839625 23755157119 79585212472 79596856422 :=
  .leaf slice bounds.1

end Direct300.S6836
