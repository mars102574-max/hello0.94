import Direct300.Schedule

namespace Direct300.S1005

def slice : Slice := ⟨3819873228, 3823486673, 11688239975, 11699871946, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 225841 := by decide +kernel

def plan : Schedule 3819873228 3823486673 11688239975 11699871946 :=
  .leaf slice bounds.1

end Direct300.S1005
