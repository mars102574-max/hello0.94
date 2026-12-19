import Direct300.Schedule

namespace Direct300.S1321

def slice : Slice := ⟨4954650145, 4958221730, 15365598429, 15377243440, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 223225 := by decide +kernel

def plan : Schedule 4954650145 4958221730 15365598429 15377243440 :=
  .leaf slice bounds.1

end Direct300.S1321
