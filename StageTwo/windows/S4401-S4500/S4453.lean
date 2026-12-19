import Direct300.Schedule

namespace Direct300.S4453

def slice : Slice := ⟨15777290319, 15780670510, 51837681038, 51849324986, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 211262 := by decide +kernel

def plan : Schedule 15777290319 15780670510 51837681038 51849324986 :=
  .leaf slice bounds.1

end Direct300.S4453
