import Direct300.Schedule

namespace Direct300.S1471

def slice : Slice := ⟨5489038511, 5492592333, 17112349846, 17123994854, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 222114 := by decide +kernel

def plan : Schedule 5489038511 5492592333 17112349846 17123994854 :=
  .leaf slice bounds.1

end Direct300.S1471
