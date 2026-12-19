import Direct300.Schedule

namespace Direct300.S6010

def slice : Slice := ⟨21004078450, 21007414541, 69967310261, 69978954212, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208506 := by decide +kernel

def plan : Schedule 21004078450 21007414541 69967310261 69978954212 :=
  .leaf slice bounds.1

end Direct300.S6010
