import Direct300.Schedule

namespace Direct300.S4651

def slice : Slice := ⟨16445925989, 16449299711, 54143183022, 54154826970, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210858 := by decide +kernel

def plan : Schedule 16445925989 16449299711 54143183022 54154826970 :=
  .leaf slice bounds.1

end Direct300.S4651
