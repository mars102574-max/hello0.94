import Direct300.Schedule

namespace Direct300.S1875

def slice : Slice := ⟨6916483572, 6919997949, 21816933653, 21828578661, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 219649 := by decide +kernel

def plan : Schedule 6916483572 6919997949 21816933653 21828578661 :=
  .leaf slice bounds.1

end Direct300.S1875
