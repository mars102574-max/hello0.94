import Direct300.Schedule

namespace Direct300.S9391

def slice : Slice := ⟨32167275756, 32170548248, 109335503203, 109347147154, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204531 := by decide +kernel

def plan : Schedule 32167275756 32170548248 109335503203 109347147154 :=
  .leaf slice bounds.1

end Direct300.S9391
