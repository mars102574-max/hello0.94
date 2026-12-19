import Direct300.Schedule

namespace Direct300.S8028

def slice : Slice := ⟨27692241629, 27695536194, 93464800164, 93476444112, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205911 := by decide +kernel

def plan : Schedule 27692241629 27695536194 93464800164 93476444112 :=
  .leaf slice bounds.1

end Direct300.S8028
