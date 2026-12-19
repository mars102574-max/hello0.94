import Direct300.Schedule

namespace Direct300.S0904

def slice : Slice := ⟨3454011432, 3457642944, 10513411044, 10525043013, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 226970 := by decide +kernel

def plan : Schedule 3454011432 3457642944 10513411044 10525043013 :=
  .leaf slice bounds.1

end Direct300.S0904
