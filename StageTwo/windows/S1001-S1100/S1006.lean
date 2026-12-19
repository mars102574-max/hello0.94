import Direct300.Schedule

namespace Direct300.S1006

def slice : Slice := ⟨3823486673, 3827099949, 11699871946, 11711503915, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 225830 := by decide +kernel

def plan : Schedule 3823486673 3827099949 11699871946 11711503915 :=
  .leaf slice bounds.1

end Direct300.S1006
