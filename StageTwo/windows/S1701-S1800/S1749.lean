import Direct300.Schedule

namespace Direct300.S1749

def slice : Slice := ⟨6472968537, 6476494134, 20349662466, 20361307476, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 220350 := by decide +kernel

def plan : Schedule 6472968537 6476494134 20349662466 20361307476 :=
  .leaf slice bounds.1

end Direct300.S1749
