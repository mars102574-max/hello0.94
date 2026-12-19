import Direct300.Schedule

namespace Direct300.S1368

def slice : Slice := ⟨5122380522, 5125946314, 15912913872, 15924558882, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 222862 := by decide +kernel

def plan : Schedule 5122380522 5125946314 15912913872 15924558882 :=
  .leaf slice bounds.1

end Direct300.S1368
