import Direct300.Schedule

namespace Direct300.S1247

def slice : Slice := ⟨4689996891, 4693578068, 14503867732, 14515512742, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 223824 := by decide +kernel

def plan : Schedule 4689996891 4693578068 14503867732 14515512742 :=
  .leaf slice bounds.1

end Direct300.S1247
