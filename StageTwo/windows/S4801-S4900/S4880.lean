import Direct300.Schedule

namespace Direct300.S4880

def slice : Slice := ⟨17217689804, 17221056407, 56809647435, 56821291383, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210413 := by decide +kernel

def plan : Schedule 17217689804 17221056407 56809647435 56821291383 :=
  .leaf slice bounds.1

end Direct300.S4880
