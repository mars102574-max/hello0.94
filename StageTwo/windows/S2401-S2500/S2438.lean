import Direct300.Schedule

namespace Direct300.S2438

def slice : Slice := ⟨8882794169, 8886266822, 28373073961, 28384718971, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 217041 := by decide +kernel

def plan : Schedule 8882794169 8886266822 28373073961 28384718971 :=
  .leaf slice bounds.1

end Direct300.S2438
