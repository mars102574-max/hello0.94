import Direct300.Schedule

namespace Direct300.S0620

def slice : Slice := ⟨2413928463, 2417625752, 7209931671, 7221563640, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 231081 := by decide +kernel

def plan : Schedule 2413928463 2417625752 7209931671 7221563640 :=
  .leaf slice bounds.1

end Direct300.S0620
