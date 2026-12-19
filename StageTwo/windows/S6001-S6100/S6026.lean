import Direct300.Schedule

namespace Direct300.S6026

def slice : Slice := ⟨21057453009, 21060788714, 70153613451, 70165257402, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208482 := by decide +kernel

def plan : Schedule 21057453009 21060788714 70153613451 70165257402 :=
  .leaf slice bounds.1

end Direct300.S6026
