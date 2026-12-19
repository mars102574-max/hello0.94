import Direct300.Schedule

namespace Direct300.S8321

def slice : Slice := ⟨28656803962, 28660093455, 96876477340, 96888121289, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205594 := by decide +kernel

def plan : Schedule 28656803962 28660093455 96876477340 96888121289 :=
  .leaf slice bounds.1

end Direct300.S8321
