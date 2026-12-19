import Direct300.Schedule

namespace Direct300.S5404

def slice : Slice := ⟨18977792493, 18981144087, 62911076922, 62922720873, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209475 := by decide +kernel

def plan : Schedule 18977792493 18981144087 62911076922 62922720873 :=
  .leaf slice bounds.1

end Direct300.S5404
