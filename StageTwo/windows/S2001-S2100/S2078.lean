import Direct300.Schedule

namespace Direct300.S2078

def slice : Slice := ⟨7628209338, 7631707263, 24180870567, 24192515575, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 218621 := by decide +kernel

def plan : Schedule 7628209338 7631707263 24180870567 24192515575 :=
  .leaf slice bounds.1

end Direct300.S2078
