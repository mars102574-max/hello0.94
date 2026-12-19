import Direct300.Schedule

namespace Direct300.S3068

def slice : Slice := ⟨11058857628, 11062294545, 35709429901, 35721074911, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214808 := by decide +kernel

def plan : Schedule 11058857628 11062294545 35709429901 35721074911 :=
  .leaf slice bounds.1

end Direct300.S3068
