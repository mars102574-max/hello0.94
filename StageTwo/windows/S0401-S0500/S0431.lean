import Direct300.Schedule

namespace Direct300.S0431

def slice : Slice := ⟨1709315105, 1713078035, 5011489413, 5023121383, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 235184 := by decide +kernel

def plan : Schedule 1709315105 1713078035 5011489413 5023121383 :=
  .leaf slice bounds.1

end Direct300.S0431
