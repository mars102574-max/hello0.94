import Direct300.Schedule

namespace Direct300.S1906

def slice : Slice := ⟨7025389625, 7028901367, 22177928946, 22189573954, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 219484 := by decide +kernel

def plan : Schedule 7025389625 7028901367 22177928946 22189573954 :=
  .leaf slice bounds.1

end Direct300.S1906
