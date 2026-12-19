import Direct300.Schedule

namespace Direct300.S0047

def slice : Slice := ⟨207790473, 212032178, 539523767, 551219200, 11695433⟩

theorem bounds : slice.Valid ∧ slice.pages = 265107 := by decide +kernel

def plan : Schedule 207790473 212032178 539523767 551219200 :=
  .leaf slice bounds.1

end Direct300.S0047
