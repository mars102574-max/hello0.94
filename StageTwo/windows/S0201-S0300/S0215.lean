import Direct300.Schedule

namespace Direct300.S0215

def slice : Slice := ⟨882222066, 886126899, 2493692501, 2505352765, 11660264⟩

theorem bounds : slice.Valid ∧ slice.pages = 244053 := by decide +kernel

def plan : Schedule 882222066 886126899 2493692501 2505352765 :=
  .leaf slice bounds.1

end Direct300.S0215
