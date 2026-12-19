import Direct300.Schedule

namespace Direct300.S0048

def slice : Slice := ⟨212032178, 216268993, 551219200, 562914634, 11695434⟩

theorem bounds : slice.Valid ∧ slice.pages = 264801 := by decide +kernel

def plan : Schedule 212032178 216268993 551219200 562914634 :=
  .leaf slice bounds.1

end Direct300.S0048
