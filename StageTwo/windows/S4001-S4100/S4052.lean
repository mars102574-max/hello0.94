import Direct300.Schedule

namespace Direct300.S4052

def slice : Slice := ⟨14418946027, 14422340644, 47168119180, 47179764188, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 212164 := by decide +kernel

def plan : Schedule 14418946027 14422340644 47168119180 47179764188 :=
  .leaf slice bounds.1

end Direct300.S4052
