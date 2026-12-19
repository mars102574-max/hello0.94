import Direct300.Schedule

namespace Direct300.S0032

def slice : Slice := ⟨143482270, 147815395, 364092250, 375787683, 11695433⟩

theorem bounds : slice.Valid ∧ slice.pages = 270821 := by decide +kernel

def plan : Schedule 143482270 147815395 364092250 375787683 :=
  .leaf slice bounds.1

end Direct300.S0032
