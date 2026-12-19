import Direct300.Schedule

namespace Direct300.S2133

def slice : Slice := ⟨7820482455, 7823976224, 24821346086, 24832991097, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 218361 := by decide +kernel

def plan : Schedule 7820482455 7823976224 24821346086 24832991097 :=
  .leaf slice bounds.1

end Direct300.S2133
