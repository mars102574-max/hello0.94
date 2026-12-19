import Direct300.Schedule

namespace Direct300.S1306

def slice : Slice := ⟨4901061236, 4904634717, 15190923289, 15202568299, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 223343 := by decide +kernel

def plan : Schedule 4901061236 4904634717 15190923289 15202568299 :=
  .leaf slice bounds.1

end Direct300.S1306
