import Direct300.Schedule

namespace Direct300.S4998

def slice : Slice := ⟨17614741757, 17618104833, 58183633464, 58195277414, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210193 := by decide +kernel

def plan : Schedule 17614741757 17618104833 58183633464 58195277414 :=
  .leaf slice bounds.1

end Direct300.S4998
