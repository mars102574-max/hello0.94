import Direct300.Schedule

namespace Direct300.S8183

def slice : Slice := ⟨28202690029, 28205981887, 95269612321, 95281256271, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205742 := by decide +kernel

def plan : Schedule 28202690029 28205981887 95269612321 95281256271 :=
  .leaf slice bounds.1

end Direct300.S8183
