import Direct300.Schedule

namespace Direct300.S0432

def slice : Slice := ⟨1713078035, 1716840540, 5023121383, 5034753353, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 235157 := by decide +kernel

def plan : Schedule 1713078035 1716840540 5023121383 5034753353 :=
  .leaf slice bounds.1

end Direct300.S0432
