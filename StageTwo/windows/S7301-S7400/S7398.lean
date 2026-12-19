import Direct300.Schedule

namespace Direct300.S7398

def slice : Slice := ⟨25613053664, 25616359848, 86129112040, 86140755986, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 206637 := by decide +kernel

def plan : Schedule 25613053664 25616359848 86129112040 86140755986 :=
  .leaf slice bounds.1

end Direct300.S7398
