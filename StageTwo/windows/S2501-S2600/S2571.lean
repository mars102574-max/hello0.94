import Direct300.Schedule

namespace Direct300.S2571

def slice : Slice := ⟨9344102334, 9347566664, 29921860214, 29933505224, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 216521 := by decide +kernel

def plan : Schedule 9344102334 9347566664 29921860214 29933505224 :=
  .leaf slice bounds.1

end Direct300.S2571
