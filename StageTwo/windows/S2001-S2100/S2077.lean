import Direct300.Schedule

namespace Direct300.S2077

def slice : Slice := ⟨7624711336, 7628209338, 24169225558, 24180870567, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 218626 := by decide +kernel

def plan : Schedule 7624711336 7628209338 24169225558 24180870567 :=
  .leaf slice bounds.1

end Direct300.S2077
