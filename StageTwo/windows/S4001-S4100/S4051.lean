import Direct300.Schedule

namespace Direct300.S4051

def slice : Slice := ⟨14415551372, 14418946027, 47156474169, 47168119180, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 212166 := by decide +kernel

def plan : Schedule 14415551372 14418946027 47156474169 47168119180 :=
  .leaf slice bounds.1

end Direct300.S4051
