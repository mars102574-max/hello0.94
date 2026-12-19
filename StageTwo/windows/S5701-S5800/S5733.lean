import Direct300.Schedule

namespace Direct300.S5733

def slice : Slice := ⟨20079035098, 20082378054, 66741936278, 66753580226, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208935 := by decide +kernel

def plan : Schedule 20079035098 20082378054 66741936278 66753580226 :=
  .leaf slice bounds.1

end Direct300.S5733
