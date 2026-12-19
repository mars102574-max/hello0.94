import Direct300.Schedule

namespace Direct300.S4693

def slice : Slice := ⟨16587594945, 16590967334, 54632228896, 54643872846, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210775 := by decide +kernel

def plan : Schedule 16587594945 16590967334 54632228896 54643872846 :=
  .leaf slice bounds.1

end Direct300.S4693
