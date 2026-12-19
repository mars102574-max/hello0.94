import Direct300.Schedule

namespace Direct300.S4134

def slice : Slice := ⟨14697182421, 14700574032, 48123009951, 48134654962, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 211976 := by decide +kernel

def plan : Schedule 14697182421 14700574032 48123009951 48134654962 :=
  .leaf slice bounds.1

end Direct300.S4134
