import Direct300.Schedule

namespace Direct300.S0241

def slice : Slice := ⟨983461274, 987343678, 2796859423, 2808519689, 11660266⟩

theorem bounds : slice.Valid ∧ slice.pages = 242651 := by decide +kernel

def plan : Schedule 983461274 987343678 2796859423 2808519689 :=
  .leaf slice bounds.1

end Direct300.S0241
