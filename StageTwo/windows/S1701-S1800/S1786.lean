import Direct300.Schedule

namespace Direct300.S1786

def slice : Slice := ⟨6603354471, 6606876684, 20780527813, 20792172823, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 220139 := by decide +kernel

def plan : Schedule 6603354471 6606876684 20780527813 20792172823 :=
  .leaf slice bounds.1

end Direct300.S1786
