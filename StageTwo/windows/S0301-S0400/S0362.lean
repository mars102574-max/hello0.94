import Direct300.Schedule

namespace Direct300.S0362

def slice : Slice := ⟨1448208508, 1452013020, 4207751645, 4219411908, 11660263⟩

theorem bounds : slice.Valid ∧ slice.pages = 237782 := by decide +kernel

def plan : Schedule 1448208508 1452013020 4207751645 4219411908 :=
  .leaf slice bounds.1

end Direct300.S0362
