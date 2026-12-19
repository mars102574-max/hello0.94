import Direct300.Schedule

namespace Direct300.S4771

def slice : Slice := ⟨16850546929, 16853916875, 55540456948, 55552100899, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210622 := by decide +kernel

def plan : Schedule 16850546929 16853916875 55540456948 55552100899 :=
  .leaf slice bounds.1

end Direct300.S4771
