import Direct300.Schedule

namespace Direct300.S4475

def slice : Slice := ⟨15851646816, 15855026273, 52093847925, 52105491873, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 211217 := by decide +kernel

def plan : Schedule 15851646816 15855026273 52093847925 52105491873 :=
  .leaf slice bounds.1

end Direct300.S4475
