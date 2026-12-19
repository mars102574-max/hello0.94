import Direct300.Schedule

namespace Direct300.S1686

def slice : Slice := ⟨6250666948, 6254198490, 19616026870, 19627671880, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 220722 := by decide +kernel

def plan : Schedule 6250666948 6254198490 19616026870 19627671880 :=
  .leaf slice bounds.1

end Direct300.S1686
