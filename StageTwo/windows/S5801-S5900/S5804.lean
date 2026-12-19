import Direct300.Schedule

namespace Direct300.S5804

def slice : Slice := ⟨20316322075, 20319663238, 67568656684, 67580300635, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208823 := by decide +kernel

def plan : Schedule 20316322075 20319663238 67568656684 67580300635 :=
  .leaf slice bounds.1

end Direct300.S5804
