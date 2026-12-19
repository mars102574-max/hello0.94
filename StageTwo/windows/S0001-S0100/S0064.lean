import Direct300.Schedule

namespace Direct300.S0064

def slice : Slice := ⟨278698504, 282784175, 736658045, 748112319, 11454274⟩

theorem bounds : slice.Valid ∧ slice.pages = 255355 := by decide +kernel

def plan : Schedule 278698504 282784175 736658045 748112319 :=
  .leaf slice bounds.1

end Direct300.S0064
