import Direct300.Schedule

namespace Direct300.S4452

def slice : Slice := ⟨15773910094, 15777290319, 51826037089, 51837681038, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 211265 := by decide +kernel

def plan : Schedule 15773910094 15777290319 51826037089 51837681038 :=
  .leaf slice bounds.1

end Direct300.S4452
