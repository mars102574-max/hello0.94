import Direct300.Schedule

namespace Direct300.S4604

def slice : Slice := ⟨16287324903, 16290700133, 53595917399, 53607561347, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210952 := by decide +kernel

def plan : Schedule 16287324903 16290700133 53595917399 53607561347 :=
  .leaf slice bounds.1

end Direct300.S4604
