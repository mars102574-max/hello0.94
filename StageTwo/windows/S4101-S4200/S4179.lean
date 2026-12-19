import Direct300.Schedule

namespace Direct300.S4179

def slice : Slice := ⟨14849769113, 14853159100, 48647035378, 48658680386, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 211875 := by decide +kernel

def plan : Schedule 14849769113 14853159100 48647035378 48658680386 :=
  .leaf slice bounds.1

end Direct300.S4179
