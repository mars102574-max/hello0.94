import Direct300.Schedule

namespace Direct300.S4050

def slice : Slice := ⟨14412156681, 14415551372, 47144829161, 47156474169, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 212169 := by decide +kernel

def plan : Schedule 14412156681 14415551372 47144829161 47156474169 :=
  .leaf slice bounds.1

end Direct300.S4050
