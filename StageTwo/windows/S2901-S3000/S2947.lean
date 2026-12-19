import Direct300.Schedule

namespace Direct300.S2947

def slice : Slice := ⟨10642614986, 10646058107, 34300383760, 34312028770, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215196 := by decide +kernel

def plan : Schedule 10642614986 10646058107 34300383760 34312028770 :=
  .leaf slice bounds.1

end Direct300.S2947
