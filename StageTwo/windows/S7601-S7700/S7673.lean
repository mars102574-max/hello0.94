import Direct300.Schedule

namespace Direct300.S7673

def slice : Slice := ⟨26521537471, 26524838457, 89331198123, 89342842074, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206312 := by decide +kernel

def plan : Schedule 26521537471 26524838457 89331198123 89342842074 :=
  .leaf slice bounds.1

end Direct300.S7673
