import Direct300.Schedule

namespace Direct300.S2737

def slice : Slice := ⟨9918367210, 9921821786, 31854931781, 31866576790, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215911 := by decide +kernel

def plan : Schedule 9918367210 9921821786 31854931781 31866576790 :=
  .leaf slice bounds.1

end Direct300.S2737
