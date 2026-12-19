import Direct300.Schedule

namespace Direct300.S1697

def slice : Slice := ⟨6289508625, 6293039111, 19744121975, 19755766983, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 220656 := by decide +kernel

def plan : Schedule 6289508625 6293039111 19744121975 19755766983 :=
  .leaf slice bounds.1

end Direct300.S1697
