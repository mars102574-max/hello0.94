import Direct300.Schedule

namespace Direct300.S0444

def slice : Slice := ⟨1758200314, 1761957796, 5162705018, 5174336989, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 234843 := by decide +kernel

def plan : Schedule 1758200314 1761957796 5162705018 5174336989 :=
  .leaf slice bounds.1

end Direct300.S0444
