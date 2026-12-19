import Direct300.Schedule

namespace Direct300.S2784

def slice : Slice := ⟨10080671258, 10084123189, 32402247222, 32413892232, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215746 := by decide +kernel

def plan : Schedule 10080671258 10084123189 32402247222 32413892232 :=
  .leaf slice bounds.1

end Direct300.S2784
