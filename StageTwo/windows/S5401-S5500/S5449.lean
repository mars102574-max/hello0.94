import Direct300.Schedule

namespace Direct300.S5449

def slice : Slice := ⟨19128587451, 19131937831, 63435054644, 63446698597, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 209399 := by decide +kernel

def plan : Schedule 19128587451 19131937831 63435054644 63446698597 :=
  .leaf slice bounds.1

end Direct300.S5449
