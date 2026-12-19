import Direct300.Schedule

namespace Direct300.S1423

def slice : Slice := ⟨5318322045, 5321881328, 16553389392, 16565034402, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 222456 := by decide +kernel

def plan : Schedule 5318322045 5321881328 16553389392 16565034402 :=
  .leaf slice bounds.1

end Direct300.S1423
