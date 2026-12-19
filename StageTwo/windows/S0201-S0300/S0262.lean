import Direct300.Schedule

namespace Direct300.S0262

def slice : Slice := ⟨1064826619, 1068692769, 3041725017, 3053385280, 11660263⟩

theorem bounds : slice.Valid ∧ slice.pages = 241635 := by decide +kernel

def plan : Schedule 1064826619 1068692769 3041725017 3053385280 :=
  .leaf slice bounds.1

end Direct300.S0262
