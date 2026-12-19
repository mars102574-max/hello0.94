import Direct300.Schedule

namespace Direct300.S1422

def slice : Slice := ⟨5314762646, 5318322045, 16541744381, 16553389392, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 222463 := by decide +kernel

def plan : Schedule 5314762646 5318322045 16541744381 16553389392 :=
  .leaf slice bounds.1

end Direct300.S1422
