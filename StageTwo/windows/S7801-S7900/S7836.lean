import Direct300.Schedule

namespace Direct300.S7836

def slice : Slice := ⟨27059355246, 27062653245, 91229161877, 91240805828, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206125 := by decide +kernel

def plan : Schedule 27059355246 27062653245 91229161877 91240805828 :=
  .leaf slice bounds.1

end Direct300.S7836
