import Direct300.Schedule

namespace Direct300.S1001

def slice : Slice := ⟨3805417756, 3809031878, 11641712095, 11653344065, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 225883 := by decide +kernel

def plan : Schedule 3805417756 3809031878 11641712095 11653344065 :=
  .leaf slice bounds.1

end Direct300.S1001
