import Direct300.Schedule

namespace Direct300.S8892

def slice : Slice := ⟨30532408203, 30535688347, 103525172450, 103536816399, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205009 := by decide +kernel

def plan : Schedule 30532408203 30535688347 103525172450 103536816399 :=
  .leaf slice bounds.1

end Direct300.S8892
