import Direct300.Schedule

namespace Direct300.S0483

def slice : Slice := ⟨1904445741, 1908187867, 5616351832, 5627983803, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 233883 := by decide +kernel

def plan : Schedule 1904445741 1908187867 5616351832 5627983803 :=
  .leaf slice bounds.1

end Direct300.S0483
