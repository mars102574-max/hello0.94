import Direct300.Schedule

namespace Direct300.S1771

def slice : Slice := ⟨6550510392, 6554033967, 20605852674, 20617497682, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 220224 := by decide +kernel

def plan : Schedule 6550510392 6554033967 20605852674 20617497682 :=
  .leaf slice bounds.1

end Direct300.S1771
