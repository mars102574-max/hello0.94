import Direct300.Schedule

namespace Direct300.S2810

def slice : Slice := ⟨10170403406, 10173853894, 32705017471, 32716662477, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 215656 := by decide +kernel

def plan : Schedule 10170403406 10173853894 32705017471 32716662477 :=
  .leaf slice bounds.1

end Direct300.S2810
