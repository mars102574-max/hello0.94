import Direct300.Schedule

namespace Direct300.S2919

def slice : Slice := ⟨10546186250, 10549630846, 33974323497, 33985968507, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215288 := by decide +kernel

def plan : Schedule 10546186250 10549630846 33974323497 33985968507 :=
  .leaf slice bounds.1

end Direct300.S2919
