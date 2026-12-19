import Direct300.Schedule

namespace Direct300.S0471

def slice : Slice := ⟨1859510612, 1863257314, 5476768197, 5488400167, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 234169 := by decide +kernel

def plan : Schedule 1859510612 1863257314 5476768197 5488400167 :=
  .leaf slice bounds.1

end Direct300.S0471
