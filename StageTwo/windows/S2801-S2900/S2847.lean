import Direct300.Schedule

namespace Direct300.S2847

def slice : Slice := ⟨10298034899, 10301483360, 33135882817, 33147527827, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215529 := by decide +kernel

def plan : Schedule 10298034899 10301483360 33135882817 33147527827 :=
  .leaf slice bounds.1

end Direct300.S2847
