import Direct300.Schedule

namespace Direct300.S0912

def slice : Slice := ⟨3483058237, 3486688239, 10606466801, 10618098769, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 226876 := by decide +kernel

def plan : Schedule 3483058237 3486688239 10606466801 10618098769 :=
  .leaf slice bounds.1

end Direct300.S0912
