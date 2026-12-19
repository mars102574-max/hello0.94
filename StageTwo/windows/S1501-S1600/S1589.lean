import Direct300.Schedule

namespace Direct300.S1589

def slice : Slice := ⟨5907639869, 5911181055, 18486460957, 18498105967, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 221325 := by decide +kernel

def plan : Schedule 5907639869 5911181055 18486460957 18498105967 :=
  .leaf slice bounds.1

end Direct300.S1589
