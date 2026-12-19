import Direct300.Schedule

namespace Direct300.S7786

def slice : Slice := ⟨26894432166, 26897731074, 90646964406, 90658608357, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206182 := by decide +kernel

def plan : Schedule 26894432166 26897731074 90646964406 90658608357 :=
  .leaf slice bounds.1

end Direct300.S7786
