import Direct300.Schedule

namespace Direct300.S6036

def slice : Slice := ⟨21090808976, 21094144440, 70270052948, 70281696896, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208467 := by decide +kernel

def plan : Schedule 21090808976 21094144440 70270052948 70281696896 :=
  .leaf slice bounds.1

end Direct300.S6036
