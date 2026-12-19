import Direct300.Schedule

namespace Direct300.S4800

def slice : Slice := ⟨16948262782, 16951631831, 55878131480, 55889775431, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210566 := by decide +kernel

def plan : Schedule 16948262782 16951631831 55878131480 55889775431 :=
  .leaf slice bounds.1

end Direct300.S4800
