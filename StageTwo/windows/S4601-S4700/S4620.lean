import Direct300.Schedule

namespace Direct300.S4620

def slice : Slice := ⟨16341324725, 16344699440, 53782220589, 53793864537, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210920 := by decide +kernel

def plan : Schedule 16341324725 16344699440 53782220589 53793864537 :=
  .leaf slice bounds.1

end Direct300.S4620
