import Direct300.Schedule

namespace Direct300.S8035

def slice : Slice := ⟨27715303215, 27718597656, 93546307811, 93557951758, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205903 := by decide +kernel

def plan : Schedule 27715303215 27718597656 93546307811 93557951758 :=
  .leaf slice bounds.1

end Direct300.S8035
