import Direct300.Schedule

namespace Direct300.S1770

def slice : Slice := ⟨6546986725, 6550510392, 20594207664, 20605852674, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 220230 := by decide +kernel

def plan : Schedule 6546986725 6550510392 20594207664 20605852674 :=
  .leaf slice bounds.1

end Direct300.S1770
