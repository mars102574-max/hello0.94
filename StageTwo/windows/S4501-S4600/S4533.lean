import Direct300.Schedule

namespace Direct300.S4533

def slice : Slice := ⟨16047600593, 16050978134, 52769196990, 52780840941, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 211097 := by decide +kernel

def plan : Schedule 16047600593 16050978134 52769196990 52780840941 :=
  .leaf slice bounds.1

end Direct300.S4533
