import Direct300.Schedule

namespace Direct300.S0443

def slice : Slice := ⟨1754442420, 1758200314, 5151073048, 5162705018, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 234869 := by decide +kernel

def plan : Schedule 1754442420 1758200314 5151073048 5162705018 :=
  .leaf slice bounds.1

end Direct300.S0443
