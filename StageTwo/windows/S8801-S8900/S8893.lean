import Direct300.Schedule

namespace Direct300.S8893

def slice : Slice := ⟨30535688347, 30538968475, 103536816399, 103548460348, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205008 := by decide +kernel

def plan : Schedule 30535688347 30538968475 103536816399 103548460348 :=
  .leaf slice bounds.1

end Direct300.S8893
