import Direct300.Schedule

namespace Direct300.S4159

def slice : Slice := ⟨14781961820, 14785352527, 48414135188, 48425780198, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 211920 := by decide +kernel

def plan : Schedule 14781961820 14785352527 48414135188 48425780198 :=
  .leaf slice bounds.1

end Direct300.S4159
