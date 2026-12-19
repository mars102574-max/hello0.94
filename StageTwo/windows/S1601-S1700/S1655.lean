import Direct300.Schedule

namespace Direct300.S1655

def slice : Slice := ⟨6141141072, 6144675628, 19255031580, 19266676587, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 220910 := by decide +kernel

def plan : Schedule 6141141072 6144675628 19255031580 19266676587 :=
  .leaf slice bounds.1

end Direct300.S1655
