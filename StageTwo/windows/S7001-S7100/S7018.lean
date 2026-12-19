import Direct300.Schedule

namespace Direct300.S7018

def slice : Slice := ⟨24355280783, 24358594508, 81704411263, 81716055215, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 207108 := by decide +kernel

def plan : Schedule 24355280783 24358594508 81704411263 81716055215 :=
  .leaf slice bounds.1

end Direct300.S7018
