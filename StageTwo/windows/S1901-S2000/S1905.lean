import Direct300.Schedule

namespace Direct300.S1905

def slice : Slice := ⟨7021877798, 7025389625, 22166283937, 22177928946, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 219490 := by decide +kernel

def plan : Schedule 7021877798 7025389625 22166283937 22177928946 :=
  .leaf slice bounds.1

end Direct300.S1905
